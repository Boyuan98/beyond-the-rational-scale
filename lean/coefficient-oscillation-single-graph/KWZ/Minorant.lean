import KWZ.Pulse
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-!
# A band-limited minorant
Only positivity of the total integral and the sign outside a bounded interval
are used. The Fourier side of A f + f'' is (A - (2π w)^2) times a norm square.
-/
namespace KWZ.Band
open Real Complex MeasureTheory Filter Topology
open scoped FourierTransform Real ContDiff
noncomputable section

def trial (A : ℝ) (t : ℝ) := (A:ℂ) * kernel t + deriv (deriv kernel) t

lemma trial_smooth (A : ℝ) : Smooth (trial A) := by
  have h := kernel_smooth
  refine ⟨?_,(contDiff_const.mul h.diff).add h.d.d.diff⟩
  exact (HasCompactSupport.mul_left (f := fun _ => (A:ℂ)) h.compact).add h.d.d.compact

lemma ft_linear {f g : ℝ → ℂ} (h : Integrable f) (k : Integrable g) (A : ℂ) (w : ℝ) :
    𝓕 (fun x => A*f x + g x) w = A*𝓕 f w + 𝓕 g w := by
  rw [ft,ft,ft,← integral_const_mul]
  apply Eq.trans _ (integral_add ((modulate_int h w).const_mul A) (modulate_int k w))
  apply integral_congr_ae
  filter_upwards with x
  unfold modulate
  ring

lemma ft_trial (A w : ℝ) :
    𝓕 (trial A) w = (((A - (2*π*w)^2) * ‖𝓕 pulse w‖^2:ℝ):ℂ) := by
  have h := kernel_smooth
  rw [trial_as_fun,ft_linear h.int h.d.d.int,
    Real.fourierIntegral_deriv h.d.int (h.d.diff.differentiable (by simp)) h.d.d.int,
    Real.fourierIntegral_deriv h.int (h.diff.differentiable (by simp)) h.d.int,
    kernel_ft]
  simp only [smul_eq_mul,kernel_ft]
  push_cast
  linear_combination (2*π*w:ℂ)^2 * (‖𝓕 pulse w‖:ℂ)^2 * Complex.I_sq
where
  trial_as_fun : trial A = fun x => (A:ℂ)*kernel x + deriv (deriv kernel) x := rfl

structure Test (g : ℝ → ℂ) (R : ℝ) : Prop extends Smooth g where
  center : 0 < (g 0).re
  radius : 0 < R
  sign : ∀ t : ℝ, R ≤ |t| → (𝓕 g t).re ≤ 0

theorem test_exists : ∃ (g : ℝ → ℂ) (R : ℝ), Test g R := by
  let d := (deriv (deriv kernel) 0).re
  let A := 1 + |d|/(kernel 0).re
  have hk := kernel_pos
  have ha : 0 < A := by unfold A;positivity
  refine ⟨trial A,(A+1)/(2*π),trial_smooth A,?_,by positivity,?_⟩
  · simp only [trial,add_re,mul_re,ofReal_re,ofReal_im,zero_mul,sub_zero]
    change 0 < A*(kernel 0).re + d
    rw [show A = _ from rfl,add_mul,div_mul_cancel₀ _ hk.ne']
    linarith only [hk,neg_le_abs d]
  · intro t ht
    rw [ft_trial,ofReal_re]
    apply mul_nonpos_of_nonpos_of_nonneg _ (sq_nonneg _)
    apply sub_nonpos.mpr
    have hb : A+1 ≤ |2*π*t| := by
      rw [abs_mul, abs_of_pos (by positivity : 0 < 2*π)]
      rw [mul_comm]; exact (div_le_iff₀ (by positivity)).mp ht
    have hc := pow_le_pow_left₀ (show 0 ≤ A+1 by positivity) hb 2
    rw [sq_abs] at hc
    nlinarith only [ha,hc]

end
end KWZ.Band
