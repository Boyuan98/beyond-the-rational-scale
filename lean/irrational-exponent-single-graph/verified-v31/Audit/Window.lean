module

public import Audit.Arithmetic
public import Audit.Progressions
public import Mathlib.Tactic.GCongr

/-! A sufficient analytic hypothesis for the sharp lower bound. This file
does not assert it. Here L denotes the logarithm of the target prime. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit
open Filter Real

def coeff (k : ℕ) := 10*(C k)^2 + 10
def cutoff (k p₀ s : ℕ) := max p₀ (max (s^10) (coeff k * s^2))
def GoodPrime (k p₀ s p : ℕ) : Prop :=
  Nat.Prime p ∧ p ≡ 1 [MOD s] ∧ cutoff k p₀ s < p

/-- The only prime distribution hypothesis used by the sharp conditional transfer. -/
def UniformWindow (k : ℕ) : Prop :=
  ∀ᶠ L : ℝ in atTop, ∀ s : ℕ, 0 < s → (s : ℝ) ≤ 2*k*L →
    ∃ p : ℕ, Nat.Prime p ∧ p ≡ 1 [MOD s] ∧ L - 1 / (s : ℝ) < log p ∧ log p ≤ L

/-- The auxiliary size restrictions on p follow from the logarithmic window. -/
theorem good_window {k : ℕ} (hw : UniformWindow k) (p₀ : ℕ) :
    ∀ᶠ L : ℝ in atTop, ∀ s : ℕ, 0 < s → (s : ℝ) ≤ 2*k*L →
      ∃ p : ℕ, GoodPrime k p₀ s p ∧ L - 1 / (s : ℝ) < log p ∧ log p ≤ L := by
  let A : ℝ := p₀ + (2*(k : ℝ))^10 + (coeff k : ℝ) * (2*k)^2
  filter_upwards [hw, eventually_ge_atTop (1 : ℝ),
    (Real.tendsto_exp_div_pow_atTop 10).eventually (eventually_gt_atTop (A*exp 1))]
    with L hL h1 h2
  intro s hs hsl
  obtain ⟨p,hp,hps,hlog,hmax⟩ := hL s hs hsl
  have hs1 : (1 : ℝ) ≤ s := by exact_mod_cast hs
  have hLp : 0 < L := by linarith
  have hle : exp (L-1) < (p : ℝ) := by
    rw [← Real.lt_log_iff_exp_lt (by exact_mod_cast hp.pos : (0 : ℝ) < p)]
    have hsmall := one_div_le_one_div_of_le (show (0 : ℝ) < 1 by norm_num) hs1
    exact lt_of_le_of_lt (by linarith) hlog
  have hbound : A*L^10 < (p : ℝ) := by
    apply lt_trans _ hle
    rw [Real.exp_sub,lt_div_iff₀ (exp_pos 1)]
    change A * exp 1 < exp L / L ^ 10 at h2
    rw [lt_div_iff₀ (by positivity)] at h2
    convert h2 using 1
    ring
  have hp₀ : (p₀ : ℝ) ≤ p₀ * L^10 :=
    le_mul_of_one_le_right (Nat.cast_nonneg _) (one_le_pow₀ h1)
  have hs10 : (s : ℝ)^10 ≤ (2*(k : ℝ))^10*L^10 := by
    rw [← mul_pow]
    gcongr
  have hs2 : (coeff k : ℝ)*(s : ℝ)^2 ≤ (coeff k : ℝ)*(2*k)^2*L^10 := by
    calc
      _ ≤ (coeff k : ℝ)*(2*k*L)^2 := by gcongr
      _ = (coeff k : ℝ)*(2*k)^2*L^2 := by ring
      _ ≤ _ := by gcongr; norm_num
  unfold A at hbound
  rw [add_mul,add_mul] at hbound
  have hsum : (p₀ : ℝ) + (s : ℝ)^10 + (coeff k : ℝ)*s^2 < p := by linarith
  have hsum' : p₀ + s^10 + coeff k*s^2 < p := by exact_mod_cast hsum
  exact ⟨p,⟨hp,hps,by unfold cutoff; omega⟩,hlog,hmax⟩

end Turaudit
