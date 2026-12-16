module

public import Audit.WordFailure

/-! The walk criterion at length 1000 with an explicit margin. Absorb a fixed coefficient before taking the 500th power. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Transport
open SimpleGraph Finset Boards Wire Filter Real
open scoped Classical
variable {N : ℝ}

def high (N : ℝ) := N^(1+epsilon)
def low (N : ℝ) := N^(1-epsilon)
def cutoff (N : ℝ) := N^((2:ℝ)/25)

theorem eventually_scaled {a b : ℝ} (hab : a<b) (C : ℝ) :
    ∀ᶠ N : ℝ in atTop, C*N^a ≤ N^b := by
  filter_upwards [eventually_gt_atTop (0:ℝ),
      (tendsto_rpow_atTop (sub_pos.mpr hab)).eventually (eventually_ge_atTop C)] with N hn h
  apply (mul_le_mul_of_nonneg_right h (rpow_nonneg hn.le _)).trans
  rw [← rpow_add hn,sub_add_cancel]

theorem walk_factor (hn : 1<N) (hc : 50000000 ≤ N^((1:ℝ)/100)) :
    2*((2*(499+1):ℕ):ℝ)^2*(5*(5/cutoff N)) ≤ N^((-7:ℝ)/100) := by
  have hp : 0<N := zero_lt_one.trans hn
  have hd : 0<cutoff N := rpow_pos_of_pos hp _
  rw [← mul_div_assoc,← mul_div_assoc,div_le_iff₀ hd]
  unfold cutoff
  rw [← rpow_add hp]
  rw [show (-7:ℝ)/100+2/25=1/100 by norm_num]
  exact le_trans (by norm_num) hc

theorem ready_large (hn : 1<N) (hc : 50000000 ≤ N^((1:ℝ)/100)) :
    Ready ((high N)^2) (cutoff N) := by
  have hp : 0<N := zero_lt_one.trans hn
  have hd : 0<cutoff N := rpow_pos_of_pos hp _
  intro n h
  have ht : (n:ℝ) ≤ N^(3:ℝ) := by
    apply h.trans
    unfold high
    rw [← rpow_mul_natCast hp.le]
    exact LossPower.prod hn (by positivity) ((by norm_num : (2:ℝ)≤50000000).trans hc)
      le_rfl (by norm_num [epsilon])
  have ha := pow_le_pow_left₀ (by positivity) (walk_factor hn hc) (499+1)
  apply lt_of_le_of_lt (mul_le_mul ha ht (by positivity) (by positivity))
  rw [← rpow_mul_natCast hp.le,← rpow_add hp]
  exact rpow_lt_one_of_one_lt_of_neg hn (by norm_num)

theorem ready_eventually :
    ∀ᶠ N : ℝ in atTop, Ready ((high N)^2) (cutoff N) := by
  filter_upwards [eventually_gt_atTop (1:ℝ),(tendsto_rpow_atTop (by norm_num :
      (0:ℝ)<1/100)).eventually (eventually_ge_atTop (50000000:ℝ))] with N hn hc
  exact ready_large hn hc

end Turaudit.Transport
