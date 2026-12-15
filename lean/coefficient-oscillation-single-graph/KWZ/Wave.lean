import Mathlib.Analysis.Distribution.FourierSchwartz
import Mathlib.Analysis.Fourier.RiemannLebesgueLemma
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Convolution
import Mathlib.Tactic.Ring

/-!
# A compactly supported smooth test function
The analytic argument below only needs odd prime powers in each fixed
multiplicative interval. We work with the real Fourier convention of mathlib.
-/
namespace KWZ.Band
open Real Complex MeasureTheory Filter Topology
open scoped FourierTransform SchwartzMap Real ComplexConjugate ContDiff
noncomputable section

def wave (w t : ℝ) : ℂ := cexp (-2 * (π:ℂ) * I * w * t)
def modulate (w : ℝ) (f : ℝ → ℂ) := fun t => wave w t * f t

lemma wave_norm (w t : ℝ) : ‖wave w t‖ = 1 := by
  simp [wave,Complex.norm_exp,mul_re,mul_im]

lemma wave_cont (w : ℝ) : Continuous (wave w) := by unfold wave;fun_prop

lemma wave_add (w s t : ℝ) : wave w (s+t) = wave w s * wave w t := by
  unfold wave
  rw [ofReal_add,mul_add,Complex.exp_add]

lemma wave_freq (w v t : ℝ) : wave (w+v) t = wave w t * wave v t := by
  unfold wave
  rw [ofReal_add,mul_add,add_mul,Complex.exp_add]

lemma wave_conj (w t : ℝ) : conj (wave w t) = wave w (-t) := by
  simp [wave,← Complex.exp_conj,map_ofNat]

lemma ft (f : ℝ → ℂ) (w : ℝ) : 𝓕 f w = ∫ t, wave w t * f t := by
  rw [Real.fourierIntegral_real_eq_integral_exp_smul]
  apply integral_congr_ae
  filter_upwards with t
  rw [smul_eq_mul,wave]
  push_cast
  ring_nf

lemma ft_modulate (w : ℝ) (f : ℝ → ℂ) (v : ℝ) :
    𝓕 (modulate w f) v = 𝓕 f (v+w) := by
  rw [ft,ft]
  simp only [wave_freq,modulate,mul_assoc]

lemma modulate_int {f : ℝ → ℂ} (hf : Integrable f) (w : ℝ) : Integrable (modulate w f) :=
  hf.mono ((wave_cont w).aestronglyMeasurable.mul hf.aestronglyMeasurable)
    (Eventually.of_forall fun t => by simp [modulate,wave_norm])

def conv (f g : ℝ → ℂ) := convolution f g (ContinuousLinearMap.mul ℝ ℂ) volume

lemma conv_apply (f g : ℝ → ℂ) (x : ℝ) :
    conv f g x = ∫ t, f t * g (x-t) := rfl

lemma ft_conv {f g : ℝ → ℂ} (hf : Integrable f) (hg : Integrable g) (w : ℝ) :
    𝓕 (conv f g) w = 𝓕 f w * 𝓕 g w := by
  have h := integral_convolution (ContinuousLinearMap.mul ℝ ℂ) (modulate_int hf w)
    (modulate_int hg w)
  rw [ft,ft,ft]
  apply Eq.trans _ h
  change _ = ∫ x, conv (modulate w f) (modulate w g) x
  apply integral_congr_ae
  filter_upwards with x
  rw [conv_apply,conv_apply,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with t
  have he : wave w t * wave w (x-t) = wave w x := by rw [← wave_add,add_sub_cancel]
  unfold modulate
  conv_lhs => rw [← he]
  ring

end
end KWZ.Band
