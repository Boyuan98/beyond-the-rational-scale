module

public import Audit.CertNeighbours

/-! Joint realization for distinct point and line requests. Representatives may be changed during this same test. Lines receive newly reserved children, while separately requested points have no parent. -/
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
variable {P L : Type} [Fintype P] [Fintype L]
variable {x : P → Pt r} {j : L → Ln r}

def alone (P L : Type) (_ : P) : Option L := none

def cut {U : Type} {w : World U} (v : View w (up P L)) : View w (alone P L) where
  frame := v.frame
  pt i := v.pt (.inl i)
  ln := v.ln
  pi := fun _ _ he => Sum.inl.inj (v.pi he)
  li := v.li
  on _ _ h := by cases h

theorem joint {A : World (↥p.W) → Prop} (hc : Enough m N b)
    (hp : Fintype.card P≤b) (hl : Fintype.card L≤b+2)
    (h₁ : Function.Injective x) (h₂ : Function.Injective j)
    (ha : Cost p.f n A) (hn : n≤100000*(b+1)) :
    ∃ w : World (↥p.W), Oriented C w.M ∧ A w ∧ ∃ v : View w (alone P L),
      (∀ i, Rel (via (val r.D w) (point r hc (x i))) (v.pv i)) ∧
      (∀ a, Rel (via (val r.D w) (lineVec r hc (j a))) (v.l a)) := by
  obtain ⟨g,hg,he⟩ := allocate hc hp hl h₁ j
  let s₀ := batch hg h₂ he
  have hs : Small (P ⊕ L × Bool) (P ⊕ L × Bool) L b := by
    have ht : Fintype.card (P ⊕ L × Bool) ≤ 3*b+4 := by
      rw [Fintype.card_sum,Fintype.card_prod,Fintype.card_bool]
      omega
    exact ⟨ht,ht,hl⟩
  let z := children hg he
  have hz := Cost.each (A:=fun i => lineCheck (z i) hc) (fun i => lineCost (z i) hc)
  obtain ⟨w,hw,⟨hi,hz'⟩,v,hv⟩ := s₀.view hc hs (ha.both hz) (by omega)
  refine ⟨w,hw,hi,cut v,fun i => hv (.inl i),?_⟩
  intro a
  exact to_line (hz' a) v a (fun c => .inr (a,c))
    (by simp) (fun _ => rfl) (fun c => hv (.inr (a,c)))

theorem line_faithful (r : Region C m p h V) (hc : Enough m N b) :
    Faithful (lineVec r hc) := by
  refine ⟨line_ne hc,?_⟩
  intro l l' he
  by_contra hn
  obtain ⟨w,_,hw,v,_,hv⟩ := joint hc (P:=Empty) (x:=Empty.elim)
    (by simp) (by simp) (fun j => j.elim) (two_inj hn)
    (cross_zero r.D (lineVec r hc l) (lineVec r hc l')) (by omega)
  exact v.lines.different (by decide : false≠true) (hv false) (hv true)
    (hw.mpr he.cross_zero)

end Turaudit.Certificate
