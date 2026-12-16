module

public import Audit.CertSame

/-! For a prescribed labelled forest of disjoint stars, choose all lower branches afresh. Transfer to the fixed homogeneous representative of each point in this very test. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Certificate
open Finset Compare Symbols ForestFill Vectors Matrix
open scoped Classical
open SimpleGraph Boards LeafSupply Catalog
variable {W : Type} [Fintype W] {G : SimpleGraph W} {q K : ℕ} {s : UnitScale} {T : Tables s G q}
    {N h : ℝ} {a : W} {C : Set Model} {m n : ℕ}
    {p : Routing.Plan (Routing.comp T K N) N} {V : Finset (↥p.W)}
variable {r : Region C m p h V}
variable {b : ℕ}

structure Stars (r : Region C m p h V) (P L : Type) where
  x : P → Pt r
  j : L → Ln r
  px : Function.Injective x
  lj : Function.Injective j
  parent : P → Option L
  hit : ∀ l, ∃ i, parent i=some l
  adj : ∀ i l, parent i=some l → G.Adj (x i).val (j l).val

variable {P L : Type} [Fintype P] [Fintype L]
variable (s₀ : Stars r P L)

theorem Stars.lift (hc : Enough m N b) (hs : Small P P L b) :
    ∃ d : Plot r P P L, d.parent=s₀.parent ∧ d.root=id ∧ d.x=s₀.x := by
  let F := used fun l => (s₀.j l).val
  have hf : F.card≤Fintype.card L := few _
  have hp := hs.points
  have hl := hs.lines
  obtain ⟨z,hz,he,ha⟩ := supply r hc s₀.x F (by omega)
  have h : ∀ i a d l, fields T d ((z i).arm a).e ≠ (s₀.j l).val :=
    fun i a d => absent (he i a d)
  exact ⟨⟨s₀.x,s₀.j,s₀.px,s₀.lj,id,Function.surjective_id,
    s₀.parent,s₀.hit,s₀.adj,z,hz,ha,h⟩,rfl,rfl,rfl⟩

theorem Stars.view {A : World (↥p.W) → Prop} (hc : Enough m N b) (hs : Small P P L b)
    (ha : Cost p.f n A) (hn : n≤180000*(b+1)) :
    ∃ w : World (↥p.W), Oriented C w.M ∧ A w ∧ ∃ v : View w s₀.parent,
      ∀ i, Rel (via (val r.D w) (point r hc (s₀.x i))) (v.pv i) := by
  obtain ⟨d,hd,hr,hx⟩ := s₀.lift hc hs
  have hi : ∀ i, Rel (point r hc (s₀.x i)) (d.z i).vec := by
    intro i
    have hi := canonical hc (d.z i)
    rw [d.here,hr,hx] at hi
    exact hi
  have hu := Cost.each (A:=fun i w => ∀ v, Rel (via (val r.D w) (d.z i).vec) v →
      v≠0 → Rel (via (val r.D w) (point r hc (s₀.x i))) v)
    (fun i => move_cost r.D (hi i) (point_ne hc _))
  obtain ⟨w,hw,⟨he,hv⟩,v,hp⟩ := d.realize hc hs (ha.both hu) (by have := hs.points;omega)
  rw [←hd]
  refine ⟨w,hw,he,v,fun i => hv i _ ?_ (v.points.1 _)⟩
  have hh := hp i
  rw [hr] at hh
  exact hh

end Turaudit.Certificate
