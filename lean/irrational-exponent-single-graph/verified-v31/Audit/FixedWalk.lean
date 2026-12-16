module

public import Audit.LossConstants

/-! Absorb the two fixed constants used by §11.7 and prove the
walk criterion at exactly L=2k. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.LossPower
open Real Filter Pairing
variable {N e d : ℝ} {D K k m : ℕ}

def colourCost (K k : ℕ) := 49*((k:ℝ)^2)^2*((8:ℝ)^(K+7))^2
def lengthCost (m : ℕ) := 6*((2*(m+1):ℕ):ℝ)^2

theorem ready (s : Scale N e d) (hD : (D:ℝ) ≤ N^(1+e))
    (hm : 40 ≤ m+1) (hl : lengthCost m ≤ N^e) :
    Ready m (1/N^((1:ℝ)/4)) ((D:ℝ)^2) := by
  intro t ht
  have hp := zero_lt_one.trans s.one
  have h₁ := raise s.one (Nat.cast_nonneg D) hD 2 (z:=3) (by push_cast;linarith [s.tiny])
  have h₂ := prod s.one (sq_nonneg (D:ℝ))
    (le_trans (by norm_num : (2:ℝ) ≤ 2080) s.large) h₁ (z:=4) (by linarith [s.tiny])
  have h₃ : 2*((2*(m+1):ℕ):ℝ)^2*(3*(1/N^((1:ℝ)/4))) ≤ N^(-(1:ℝ)/8) := by
    rw [show 2*((2*(m+1):ℕ):ℝ)^2*(3*(1/N^((1:ℝ)/4))) =
      lengthCost m * (1/N^((1:ℝ)/4)) from by unfold lengthCost; ring,one_div,
      ← rpow_neg hp.le]
    exact prod s.one (rpow_nonneg hp.le _) hl le_rfl (by linarith [s.tiny])
  have hm' : (40:ℝ) ≤ ((m+1:ℕ):ℝ) := by exact_mod_cast hm
  have h₄ := raise s.one (by positivity) h₃ (m+1) (z:=-5) (by linarith)
  exact lt_of_le_of_lt (prod s.one (Nat.cast_nonneg t) h₄ (ht.trans h₂) (z:=-1) (by norm_num))
    (rpow_lt_one_of_one_lt_of_neg s.one (by norm_num))

theorem cap_bound (s : Scale N e d) (hD : (D:ℝ) ≤ N^(1+e))
    (hc : colourCost K k ≤ N^e) :
    (N^2)^6 * Low.cap D k K (N^((1:ℝ)/4)) ≤ N^(15+1/4+4*e) := by
  have hp := zero_lt_one.trans s.one
  have h₁ := raise s.one (Nat.cast_nonneg D) hD 3 (z:=3+3*e) (by push_cast;linarith)
  have h₂ := prod s.one (rpow_nonneg hp.le ((1:ℝ)/4)) h₁ le_rfl
    (z:=3+3*e+1/4) (by linarith)
  have h₃ := prod s.one (show 0 ≤ colourCost K k by unfold colourCost;positivity)
    h₂ hc (z:=3+1/4+4*e) (by linarith)
  have h₄ := raise s.one (sq_nonneg N) (a:=2) (by rw [rpow_two]) 6 (z:=12) (by norm_num)
  rw [show Low.cap D k K (N^((1:ℝ)/4)) =
    (D:ℝ)^3 * N^((1:ℝ)/4) * colourCost K k from by unfold Low.cap colourCost;ring]
  exact prod s.one (by unfold colourCost;positivity) h₄ h₃ (by linarith)

end Turaudit.LossPower
