module

public import Audit.RouteLarge

/-! Numerical checks for the dilation and the covered rectangle. The matching is trimmed before reserving its two projections. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Routing
open Selector Finset Transport Matching Boards Real Filter
open scoped Classical
variable {N v a b c d : ℝ} {V : Type*} [Fintype V] {C : Comp V}

theorem Large.ratio_one (h : Large N) : 1 ≤ ratioSize N :=
  one_le_rpow h.one.le (by norm_num [epsilon])

theorem Large.trim (h : Large N) :
    4*(⌈ratioSize N⌉₊:ℝ) ≤ matchSize N ratioCut := by
  have ht : 8*ratioSize N < matchSize N ratioCut :=
    h.gain (by norm_num) (by norm_num [epsilon,ratioCut])
  linarith only [ht,Matching.ceil_le h.ratio_one]

theorem Large.reserve (h : Large N) (hv : low N/2 ≤ v)
    (ht : v ≤ a + 2*(⌈ratioSize N⌉₊:ℝ)) : Routing.reserve N ≤ a := by
  have h₁ : 4*Routing.reserve N < low N := h.gain (by norm_num) (by norm_num [epsilon])
  have h₂ : 16*ratioSize N < low N := h.gain (by norm_num) (by norm_num [epsilon])
  linarith only [hv,ht,h₁,h₂,Matching.ceil_le h.ratio_one]

theorem Large.dilate (h : Large N) (hv : low N/2 ≤ (Fintype.card V:ℝ))
    (hc : Complete C N) :
    ∃ A Z T, Dilation C A Z T ∧ ratioSize N ≤ (A.card:ℝ) ∧ Routing.reserve N ≤ (Z.card:ℝ) := by
  have hs := hc.obtain_one ratioCut (by norm_num [epsilon,ratioCut])
    (by norm_num [epsilon,ratioCut]) true
  obtain ⟨A,Z,T,hd,ha,hz⟩ := dilation hs (h.initial hv) h.trim
  exact ⟨A,Z,T,hd,ha.symm ▸ (Nat.le_ceil _),h.reserve hv (by exact_mod_cast hz)⟩

theorem Large.rect (h : Large N) :
    coveredSize N + needSize N diffCut ≤ Routing.reserve N * ratioSize N := by
  have h₁ : needSize N diffCut ≤ coveredSize N :=
    rpow_le_rpow_of_exponent_le h.one.le (by norm_num [epsilon,diffCut])
  have h₂ : 2*coveredSize N < Routing.reserve N * ratioSize N := by
    unfold Routing.reserve ratioSize
    rw [← rpow_add h.pos]
    exact h.gain (by norm_num) (by norm_num [epsilon])
  linarith only [h₁,h₂]

omit [Fintype V] in
theorem Large.mass {A Z : Finset V} {D : Finset (Finset (V × V))} (h : Large N)
    (ha : ratioSize N ≤ (A.card:ℝ)) (hz : Routing.reserve N ≤ (Z.card:ℝ))
    (hm : (((Z ×ˢ A) \ covered D).card:ℝ) < needSize N diffCut) :
    coveredSize N ≤ ((covered D).card:ℝ) := by
  have he := h.rect.trans (mul_le_mul hz ha
    (show 0 ≤ ratioSize N from rpow_nonneg h.pos.le _) (Nat.cast_nonneg _))
  have hu := Nat.sub_le_iff_le_add.mp (le_card_sdiff (covered D) (Z ×ˢ A))
  rw [card_product] at hu
  have hh : (Z.card:ℝ)*A.card ≤ (((Z ×ˢ A) \ covered D).card:ℝ) + ((covered D).card:ℝ) := by
    exact_mod_cast hu
  linarith only [he,hm,hh]

end Turaudit.Routing
