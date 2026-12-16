module

public import Audit.WordWalkPower

/-! Exponents for the failure bound and the remaining per-pair error. All order thresholds can depend on the two fixed finite budgets. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Transport
open SimpleGraph Finset Boards Wire Filter Real
open scoped Classical
variable {N : ℝ} {K m : ℕ}

def totalLoss (N : ℝ) := N^((21:ℝ)/10)
def pairLoss (N : ℝ) := N^((19:ℝ)/10)
def dropped (N : ℝ) := N^((1:ℝ)/5)

theorem total_eventually (K : ℕ) :
    ∀ᶠ N : ℝ in atTop, 10*(high N)^2*cutoff N*3^(K+9) ≤ totalLoss N := by
  have hh : (1+epsilon)*2+2/25 < 21/10 := by norm_num [epsilon]
  filter_upwards [eventually_gt_atTop (0:ℝ),eventually_scaled hh (10*3^(K+9))]
    with N hn h
  unfold high cutoff totalLoss
  rw [rpow_add hn,rpow_mul hn.le,rpow_two] at h
  apply le_trans _ h
  exact le_of_eq (by ring)

theorem pair_eventually (m : ℕ) :
    ∀ᶠ N : ℝ in atTop, m*(pairLoss N+24*high N) ≤ (low N)^2 := by
  have hh : (19:ℝ)/10 < (1-epsilon)*2 := by norm_num [epsilon]
  filter_upwards [eventually_gt_atTop (1:ℝ),eventually_scaled hh (25*m)] with N hn h
  have hp := zero_lt_one.trans hn
  have hv : high N ≤ pairLoss N := rpow_le_rpow_of_exponent_le hn.le (by norm_num [epsilon])
  unfold low
  rw [rpow_mul hp.le,rpow_two] at h
  change 25*(m:ℝ)*pairLoss N ≤ _ at h
  exact le_trans (mul_le_mul_of_nonneg_left
    (show pairLoss N+24*high N ≤ 25*pairLoss N by linarith) (Nat.cast_nonneg _)) (by
      rw [← mul_assoc,mul_comm (m:ℝ)]
      exact h)

structure Room (N : ℝ) (K m : ℕ) : Prop where
  one : 1<N
  walk : Ready ((high N)^2) (cutoff N)
  total : 10*(high N)^2*cutoff N*3^(K+9) ≤ totalLoss N
  pair : m*(pairLoss N+24*high N) ≤ (low N)^2
  options : ((m*(4+2*K):ℕ):ℝ) ≤ low N

theorem room (K m : ℕ) : ∀ᶠ N : ℝ in atTop, Room N K m := by
  filter_upwards [eventually_gt_atTop (1:ℝ),ready_eventually,total_eventually K,pair_eventually m,
    (tendsto_rpow_atTop (by norm_num [epsilon] : 0<1-epsilon)).eventually
      (eventually_ge_atTop ((m*(4+2*K):ℕ):ℝ))] with N h₁ h₂ h₃ h₄ h₅
  exact ⟨h₁,h₂,h₃,h₄,h₅⟩

end Turaudit.Transport
