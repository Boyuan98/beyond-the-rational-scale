module

public import Audit.RouteShapes

/-! A common domain of at least N^(1−4200 epsilon) for two different maps. The aggregate diagonal is bounded directly by the number of matchings times the number of starts. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Routing
open Selector Finset Transport Matching Boards Real Filter
open scoped Classical
variable {N v a b c d : ℝ} {V : Type*} [Fintype V] {C : Comp V}

theorem Large.moment (h : Large N) :
    high N*(coverSize N diffCut*high N + (coverSize N diffCut)^2*baseSize N) <
      (coveredSize N)^2 := by
  have hn := h.pos
  have h₁ : 2*(high N*(coverSize N diffCut*high N)) < (coveredSize N)^2 := by
    unfold high coverSize coveredSize
    simp only [← rpow_mul_natCast hn.le,← rpow_add hn]
    exact h.gain (by norm_num) (by norm_num [diffCut,epsilon])
  have h₂ : 2*(high N*((coverSize N diffCut)^2*baseSize N)) < (coveredSize N)^2 := by
    unfold high coverSize baseSize coveredSize
    simp only [← rpow_mul_natCast hn.le,← rpow_add hn]
    exact h.gain (by norm_num) (by norm_num [diffCut,epsilon])
  linarith only [h₁,h₂]

theorem Large.double {D : Finset (Finset (V × V))} (h : Large N)
    (hv : (Fintype.card V:ℝ) ≤ high N) (hd : (D.card:ℝ) ≤ coverSize N diffCut)
    (hm : coveredSize N ≤ ((covered D).card:ℝ)) :
    (Fintype.card V:ℝ)*((D.card:ℝ)*Fintype.card V + (D.card:ℝ)^2*baseSize N) <
      ((covered D).card:ℝ)^2 := by
  have hc : 0≤coveredSize N := rpow_nonneg h.pos.le _
  have hb : 0≤baseSize N := rpow_nonneg h.pos.le _
  have hh : 0≤high N := rpow_nonneg h.pos.le _
  have hf : 0≤coverSize N diffCut := rpow_nonneg h.pos.le _
  apply lt_of_le_of_lt _ (h.moment.trans_le (pow_le_pow_left₀ hc hm 2))
  exact mul_le_mul hv (add_le_add (mul_le_mul hd hv (Nat.cast_nonneg _) hf)
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) hd 2) hb))
    (by positivity) hh

theorem Large.maps (h : Large N) (h₁ : low N/2 ≤ (Fintype.card V:ℝ))
    (h₂ : (Fintype.card V:ℝ) ≤ high N) (hc : Complete C N) :
    ∃ S U T, Maps C S U T ∧ baseSize N ≤ (S.card:ℝ) := by
  obtain ⟨A,Z,T,ht,ha,hz⟩ := h.dilate h₁ hc
  have ho : off (Z ×ˢ A) := by
    rintro ⟨x,y⟩ he hxy
    obtain ⟨hx,hy⟩ := mem_product.mp he
    exact disjoint_left.mp ht.free hy ((show x=y from hxy) ▸ hx)
  obtain ⟨D,hd,hs,hm⟩ := hc.decompose diffCut (by norm_num [diffCut,epsilon])
    (by norm_num [diffCut,epsilon]) false _ ho
  have hg := h.double h₂ hs (h.mass ha hz hm)
  have hb : 0≤baseSize N := rpow_nonneg h.pos.le _
  obtain ⟨Y,hy,F,hf,he,hh⟩ := domain hd hb hg
  exact ⟨_,_,_,mappings ht hd hy hf he,hh⟩

end Turaudit.Routing
