module

public import Audit.CertJoin

/-! Two potentially overlapping line certificates are compared over the union of their sets of intermediate points. Only one point root is used for each repeated neighbour. -/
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
variable {l : Ln r} {z z' : PairAt r l}

theorem line_same (hc : Enough m N b) (z z' : PairAt r l) :
    Rel (z.vec hc) (z'.vec hc) := by
  have hn : Fintype.card ↥(pool z z')≤4 := by rw [Fintype.card_coe];exact pool_count z z'
  have hs : Small ↥(pool z z') ↥(pool z z') Unit b :=
    ⟨by omega,by omega,by simp⟩
  obtain ⟨w,_,⟨h,ha,ha'⟩,v,hv⟩ := (common z z').view hc hs
    ((cross_zero r.D (z.vec hc) (z'.vec hc)).both ((z.cost hc).both (z'.cost hc))) (by omega)
  have H : ∀ u : PairAt r l, (∀ a, u.x a ∈ pool z z') → u.check hc w →
      Rel (via (val r.D w) (u.vec hc)) (v.l ()) := by
    intro u hu hh
    let i : Bool → ↥(pool z z') := fun a => ⟨u.x a,hu a⟩
    exact PairAt.read hh v () i
      (fun e => Bool.false_ne_true (u.inj (congrArg Subtype.val e)))
      (fun _ => rfl) (fun a => hv (i a))
  have h₁ := H z (fun a => mem_union_left _ (present z.x a)) ha
  have h₂ := H z' (fun a => mem_union_right _ (present z'.x a)) ha'
  exact cross_rel (z.ne hc) (z'.ne hc) (h.mp (h₁.trans h₂.symm).cross_zero)

theorem second (hc : Enough m N b) (l : Ln r) (x : Pt r) :
    ∃ y : Pt r, x≠y ∧ G.Adj y.val l.val := by
  obtain ⟨y,hy,hn⟩ := hc.pick (r.stock.many _ l.property) (F:={x.val}) (by rw [card_singleton];omega)
  obtain ⟨he,hj⟩ := LeafSupply.near_iff.mp hy
  exact ⟨⟨y,he⟩,fun h => hn (mem_singleton.mpr (congrArg Subtype.val h.symm)),hj.symm⟩

theorem through (hc : Enough m N b) {x : Pt r} (h : G.Adj x.val l.val) :
    ∃ z : PairAt r l, z.x false=x := by
  obtain ⟨y,hy,ha⟩ := second hc l x
  refine ⟨⟨two x y,two_inj hy,?_⟩,rfl⟩
  intro i
  cases i
  · exact h
  · exact ha

theorem neighbours (hc : Enough m N b) (l : Ln r) : Nonempty (PairAt r l) := by
  obtain ⟨x,hx,_⟩ := hc.pick (r.stock.many _ l.property) (F:=∅) (by simp)
  obtain ⟨he,hj⟩ := LeafSupply.near_iff.mp hx
  obtain ⟨z,_⟩ := through hc (l:=l) (x:=⟨x,he⟩) hj.symm
  exact ⟨z⟩

end Turaudit.Certificate
