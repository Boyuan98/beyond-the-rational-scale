module

public import Audit.MassPositive

/-! No maximization of a limiting codegree exponent is needed. A zero-exponent band would force excess of positive exponent on the opposite side. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Subcritical
open Finset SimpleGraph Rect Cubic CycleGroup Filter PowScale
open scoped Classical
variable {X : ℕ → Type*} [∀ i, Fintype (X i)] {b : Base}
variable {E Y : ℕ → Type*} [∀ i, Fintype (E i)] [∀ i, Fintype (Y i)] {n m R : ℕ → ℕ}
    {hn : ∀ i, R0.Legal (n i)} {F : ∀ i, E i → Y i → Prop}
    {J : ∀ i, SimpleGraph (X i)}
variable {φ : ℕ → ℕ} {H I : ∀ i, Rect.Reln (X i)} {a d j : ℕ → ℕ} {r s κ : ℝ}
variable {q p U c : ℕ → ℕ} {all : Bool} {t : ℝ}

theorem Start.zero (h : Start b J H j R) (hv : Ambient hn F J b m R)
    (hj : UpperRate b (wall ∘ j) 0) : False := by
  obtain ⟨a,ha⟩ := Small.rate_above b (by norm_num : (0:ℝ)≤1/10)
  have hc := h.opposite hv ha.hi ((hj.lt ha.lo (by norm_num)).mono fun _ he => he.le)
  obtain ⟨k,hk,ht⟩ := start_of_excess hv (H:=fun i => rev (H i))
    (h.data.mono fun _ hi => hi.inside.dual) ha.lo.pos hc
  exact hk.large hv (ha.lo.sub (ht.mono fun _ he => he.le)) (by norm_num)

theorem Start.eliminate (h : Start b J H j R) (hv : Ambient hn F J b m R) : False := by
  obtain ⟨φ,hφ,r,hr⟩ := (h.width hv).extract (Eventually.of_forall fun _ => wall_pos _)
  rcases le_or_gt r 0 with h₀|h₀
  · exact (h.subseq hφ).zero (hv.subseq hφ) (hr.hi.relax h₀)
  · exact (h.subseq hφ).strictly_positive (hv.subseq hφ) hr h₀

theorem sparse (hv : Ambient hn F J b m R)
    (hi : ∀ᶠ i in atTop, Inside (J i) (H i)) (ha : ∀ᶠ i in atTop, 0<a i)
    (hm : LowerRate b (fun i => excess (H i) (a i)) 4) : False := by
  obtain ⟨_,h,_⟩ := start_of_excess hv hi ha hm
  exact h.eliminate hv

end Turaudit.Subcritical
