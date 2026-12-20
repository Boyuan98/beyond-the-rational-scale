module

public import Audit.CompareForms

/-! Close the numerical estimates without assuming an upper bound for the retained index set. A fixed row is injective into the label alphabet by the matching property. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Compare
open Finset Catalog
open scoped Classical
open Boards Real LeafSupply
variable {U Z I : Type} {f : Labels U Z} {b : Bool} {p q : U × U} {x y : U}
    {S : Finset (Atom U)} {n m k : ℕ} {w : World U} {P Q R : World U → Prop}
variable {o : U} {B : Finset U} {j : ℕ} {Λ : ℝ}
variable {V : Finset U} {c d : U}
variable [Fintype U] [Fintype Z]
variable {N : ℝ}

theorem Scale.alphabet (h : Scale f Λ) : size U ≤ size Z := by
  obtain ⟨z⟩ := h.nonempty
  have hi : Function.Injective (fun x => f false (z,x)) := fun x y => h.proper.left false z x y
  exact Nat.cast_le.mpr (Fintype.card_le_of_injective _ hi)

theorem factor_pos (hn : Routing.Large N) : 0<factor N := rpow_pos_of_pos hn.pos _

theorem power_H (hn : Routing.Large N) :
    H (factor N) ≤ N^((1:ℝ)/10000) := by
  have hh : (2:ℝ)^192 ≤ (N^epsilon)^192 :=
    pow_le_pow_left₀ (by norm_num) ((show (2:ℝ)≤1000000 by norm_num).trans hn.cost.le) _
  unfold H factor
  apply (mul_le_mul_of_nonneg_right hh (pow_nonneg (rpow_nonneg hn.pos.le _) _)).trans
  rw [← rpow_mul_natCast hn.pos.le,← rpow_mul_natCast hn.pos.le,← rpow_add hn.pos]
  exact rpow_le_rpow_of_exponent_le hn.one.le (by norm_num [epsilon])

theorem large_set (hn : Routing.Large N) (h₁ : Routing.finalSize N ≤ size U) :
    rightMin N ≤ small U (factor N) := by
  rw [small,le_div_iff₀ (mul_pos (by norm_num : (0:ℝ)<16) (factor_pos hn))]
  apply le_trans _ h₁
  rw [mul_left_comm]
  unfold rightMin factor
  rw [← rpow_add hn.pos]
  exact (hn.gain (by norm_num) (by norm_num [epsilon])).le

theorem cap (hn : Routing.Large N) (h : Scale f (factor N))
    (hz : size Z ≤ Routing.labelSize N) : 2*size (Bundle U (factor N)) ≤ GeoMix.qMax N := by
  have hx := h.alphabet.trans hz
  have hh := mul_le_mul (power_H hn) hx h.pos.le (rpow_nonneg hn.pos.le _)
  apply (mul_le_mul_of_nonneg_left ((bound h).trans hh) (by norm_num : (0:ℝ)≤2)).trans
  unfold Routing.labelSize
  rw [← rpow_add hn.pos]
  exact (hn.gain (by norm_num) (by norm_num [epsilon])).le

theorem gap (hn : Routing.Large N) : GeoMix.qMax N < (rightMin N)^2 := by
  unfold GeoMix.qMax rightMin
  rw [← rpow_mul_natCast hn.pos.le]
  exact rpow_lt_rpow_of_exponent_lt hn.one (by norm_num)

end Turaudit.Compare
