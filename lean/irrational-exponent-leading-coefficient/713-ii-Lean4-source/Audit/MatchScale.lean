module

public import Audit.MatchWindow

/-! The physical degree cap N^(1+epsilon) can be enlarged to N^(1+theta). A one-third conflict cutoff costs one extra factor N^theta. These constants cover the ceilings in the common-neighbour argument. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Matching
open Finset Pairing Transport
open scoped Classical
open Real Filter Boards
variable {K : ℕ} {N θ H L R B r t j M : ℝ}

theorem Window.scale (h : Window N θ K) :
    Scale (topSize N θ) (lightSize N θ) (richSize N θ) (riskSize N θ)
      (sampleSize N θ) (splitSize N θ) (edgeSize N θ) (matchSize N θ) K := by
  have hn := h.pos
  have ht := h.small
  have hh := h.tiny
  have hk : (0:ℝ) ≤ K := Nat.cast_nonneg _
  unfold topSize lightSize richSize riskSize sampleSize splitSize edgeSize matchSize
  refine ⟨by positivity,by positivity,one_le_rpow h.one.le (by linarith),
    one_le_rpow h.one.le (by linarith),by positivity,by positivity,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [← rpow_mul_natCast hn.le]
    exact h.gain (by linarith) (by push_cast;linarith)
  · rw [← rpow_mul_natCast hn.le,← rpow_add hn]
    exact (h.gain (by linarith) (by push_cast;linarith)).le
  · rw [mul_assoc,← rpow_mul_natCast hn.le,← rpow_add hn]
    exact (h.gain (by linarith) (by push_cast;linarith)).le
  · rw [mul_assoc,← rpow_mul_natCast hn.le,← rpow_mul_natCast hn.le,← rpow_add hn,
      ← rpow_mul_natCast hn.le]
    exact (h.gain (by linarith) (by push_cast;linarith)).le
  · exact (h.gain (by linarith) (by linarith)).le
  · rw [mul_assoc,← rpow_mul_natCast hn.le,← rpow_add hn,← rpow_add hn]
    exact h.gain (by linarith) (by push_cast;linarith)
  · rw [mul_left_comm,← rpow_add hn]
    exact (h.gain (by linarith) (by linarith)).le

end Turaudit.Matching
