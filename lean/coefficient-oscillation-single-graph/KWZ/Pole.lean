import KWZ.Pulse
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Tactic.Linarith

/-! # The pole at one as a one-sided exponential -/
namespace KWZ.Band
open Real Complex MeasureTheory Filter Topology Set
open scoped FourierTransform Real
noncomputable section

def side (σ : ℝ) : ℝ → ℂ := (Ioi 0).indicator fun t => cexp (-(σ:ℂ) * t)

lemma side_int {σ : ℝ} (hs : 0 < σ) : Integrable (side σ) :=
  (integrableOn_exp_mul_complex_Ioi (a := -(σ:ℂ)) (by simpa using hs) 0).integrable_indicator
    measurableSet_Ioi

lemma side_meas (σ : ℝ) : Measurable (side σ) := by
  refine Measurable.indicator ?_ measurableSet_Ioi
  fun_prop

lemma side_norm {σ : ℝ} (hs : 0 ≤ σ) (t : ℝ) : ‖side σ t‖ ≤ 1 := by
  by_cases ht : 0 < t
  · rw [side,indicator_of_mem (mem_Ioi.mpr ht),Complex.norm_exp]
    simp only [mul_re,neg_re,ofReal_re,ofReal_im,mul_zero,sub_zero]
    exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hs) ht.le)
  · simp [side,Set.indicator_of_notMem,ht]

def line (σ u : ℝ) : ℂ := σ + 2 * (π:ℂ) * I * u

lemma line_re (σ u : ℝ) : (line σ u).re = σ := by simp [line,mul_re,mul_im]

lemma side_ft {σ : ℝ} (hs : 0 < σ) (u : ℝ) : 𝓕 (side σ) u = 1 / line σ u := by
  have ht : (-line σ u).re < 0 := by rw [neg_re,line_re];linarith
  rw [ft]
  calc
    _ = ∫ t : ℝ, (Ioi 0).indicator (fun v : ℝ => cexp (-line σ u * v)) t := by
      apply integral_congr_ae
      filter_upwards with t
      by_cases h : 0 < t
      · rw [side,indicator_of_mem (mem_Ioi.mpr h),indicator_of_mem (mem_Ioi.mpr h),wave,
          ← Complex.exp_add,line]
        congr 1
        ring
      · simp [side,Set.indicator_of_notMem,h]
    _ = _ := by rw [integral_indicator measurableSet_Ioi,integral_exp_mul_complex_Ioi ht];simp

lemma ft_flip {f g : ℝ → ℂ} (hf : Integrable f) (hg : Integrable g) :
    (∫ x, 𝓕 f x * g x) = ∫ y, f y * 𝓕 g y := by
  simpa [smul_eq_mul] using
    (VectorFourier.integral_fourierIntegral_smul_eq_flip (L := innerₗ ℝ)
      Real.continuous_fourierChar continuous_inner hf hg)

def mainTerm (g : ℝ → ℂ) (σ y : ℝ) := ∫ t, side σ (t+y) * 𝓕 g t

theorem pole_identity {g : ℝ → ℂ} (h : Smooth g) {σ : ℝ} (hs : 0 < σ) (y : ℝ) :
    (∫ u, (1 / line σ u) * modulate (-y) g u) = mainTerm g σ y := by
  simp_rw [← side_ft hs]
  rw [ft_flip (side_int hs) (modulate_int h.int _)]
  simp_rw [ft_modulate]
  rw [← integral_add_right_eq_self (fun t => side σ t * 𝓕 g (t + -y)) y]
  simp only [add_neg_cancel_right,mainTerm]

end
end KWZ.Band
