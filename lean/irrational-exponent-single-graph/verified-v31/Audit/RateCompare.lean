module

public import Audit.Rate

/-! Cancellation with a known nonvanishing denominator. A loss of smaller order can be discarded without fixing an implicit multiplicative constant. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.PowScale
open Filter Real Topology
open scoped Classical
variable {b : Base} {u v w : ℕ → ℕ} {a c d : ℝ} {j : ℕ}

theorem LowerRate.div (hu : LowerRate b u a) (h : ∀ᶠ i in atTop, u i ≤ v i*w i)
    (hv : UpperRate b v c) (hd : c+d≤a) : LowerRate b w d := by
  refine ⟨fun ε he => ?_⟩
  filter_upwards [b.large.eventually (eventually_gt_atTop 1),h,
    hu.est (ε/2) (by linarith),hv.est.bound (ε/2) (by linarith)] with i hi h₁ h₂ h₃
  have hn : 0<b.N i := zero_lt_one.trans hi
  apply (mul_le_mul_iff_right₀ (rpow_pos_of_pos hn (c+ε/2))).mp
  rw [← rpow_add hn]
  apply (rpow_le_rpow_of_exponent_le hi.le (by linarith : c+ε/2+(d-ε)≤a-ε/2)).trans
  apply h₂.trans
  apply le_trans (Nat.cast_le.mpr h₁)
  rw [Nat.cast_mul]
  exact mul_le_mul_of_nonneg_right h₃ (Nat.cast_nonneg _)

theorem UpperRate.div (hu : UpperRate b u a) (h : ∀ᶠ i in atTop, v i*w i ≤ u i)
    (hv : LowerRate b v c) (hd : a≤c+d) : UpperRate b w d := by
  refine ⟨nat_bound fun ε he => ?_⟩
  filter_upwards [b.large.eventually (eventually_gt_atTop 1),h,
    hu.est.bound (ε/2) (by linarith),hv.est (ε/2) (by linarith)] with i hi h₁ h₂ h₃
  have hn : 0<b.N i := zero_lt_one.trans hi
  apply (mul_le_mul_iff_right₀ (rpow_pos_of_pos hn (c-ε/2))).mp
  rw [← rpow_add hn]
  apply le_trans _ (rpow_le_rpow_of_exponent_le hi.le
    (by linarith : a+ε/2 ≤ c-ε/2+(d+ε)))
  apply le_trans _ h₂
  apply le_trans _ (Nat.cast_le.mpr h₁)
  rw [Nat.cast_mul]
  exact mul_le_mul_of_nonneg_right h₃ (Nat.cast_nonneg _)

theorem UpperRate.sum (hu : UpperRate b u a) (hv : UpperRate b v c)
    (hd : a ≤ d) (hd' : c ≤ d) : UpperRate b (fun i => u i+v i) d := by
  refine ⟨nat_bound fun ε he => ?_⟩
  have hf : 0<ε/2 := by linarith
  filter_upwards [b.dominates hf 2,b.pos,(hu.relax hd).est.bound _ hf,
    (hv.relax hd').est.bound _ hf] with i hi hn h₁ h₂
  rw [Nat.cast_add,show d+ε=d+ε/2+ε/2 by ring,rpow_add hn]
  apply (add_le_add h₁ h₂).trans
  rw [← mul_two]
  exact mul_le_mul_of_nonneg_left hi.le (rpow_nonneg hn.le _)

theorem LowerRate.keep (hu : LowerRate b u a) (h : ∀ᶠ i in atTop, u i ≤ v i+w i)
    (hw : UpperRate b w c) (hd : c<a) : LowerRate b v a := by
  apply hu.div (v:=fun _ => 2) _ (fixedUpper _ _) (by linarith)
  filter_upwards [h,((fixedUpper b 2).mul hw).lt hu (by linarith)] with i hi hh
  omega

theorem LowerRate.charge (h : LowerRate b u a) (h₁ : ∀ᶠ i in atTop, u i ≤ j*v i) :
    LowerRate b v a := h.div h₁ (fixedUpper _ _) (by linarith)

theorem UpperRate.charge (h : UpperRate b u a) (h₁ : ∀ᶠ i in atTop, v i ≤ j*u i) :
    UpperRate b v a := ((fixedUpper b j).mul h).relax (by linarith) |>.sub h₁

theorem LowerRate.times (h : LowerRate b u a) (k : LowerRate b v c)
    (ht : ∀ᶠ i in atTop, u i*v i ≤ w i) (hd : d≤a+c) : LowerRate b w d :=
  ((h.mul k).sub ht).relax hd

end Turaudit.PowScale
