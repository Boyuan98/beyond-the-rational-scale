import KWZ.Wave

/-! # The autocorrelation of a real even bump -/
namespace KWZ.Band
open Real Complex MeasureTheory Filter Topology
open scoped FourierTransform SchwartzMap Real ComplexConjugate ContDiff
noncomputable section

structure Smooth (f : ℝ → ℂ) : Prop where
  compact : HasCompactSupport f
  diff : ContDiff ℝ ∞ f

variable {f : ℝ → ℂ}

lemma Smooth.int (h : Smooth f) : Integrable f :=
  h.diff.continuous.integrable_of_hasCompactSupport h.compact

lemma Smooth.d (h : Smooth f) : Smooth (deriv f) :=
  ⟨h.compact.deriv,ContDiff.deriv' (by simpa using h.diff)⟩

lemma Smooth.transform (h : Smooth f) : Integrable (𝓕 f) := by
  let g := h.compact.toSchwartzMap h.diff
  have hi : Integrable (⇑((SchwartzMap.fourierTransformCLM ℂ) g)) :=
    SchwartzMap.integrable _
  rw [SchwartzMap.fourierTransformCLM_apply] at hi
  exact hi

lemma Smooth.area (h : Smooth f) : (∫ x, 𝓕 f x) = f 0 := by
  have ht := congrFun (h.diff.continuous.fourier_inversion h.int h.transform) 0
  rw [Real.fourierIntegralInv_eq_fourierIntegral_neg,neg_zero,ft] at ht
  simpa [wave] using ht

def bump : ContDiffBump (0:ℝ) := ⟨1,2,by norm_num,by norm_num⟩
def pulse (x : ℝ) : ℂ := ↑(bump x)

lemma pulse_smooth : Smooth pulse := by
  refine ⟨bump.hasCompactSupport.comp_left (g := Complex.ofReal) ofReal_zero,?_⟩
  exact Complex.ofRealCLM.contDiff.comp bump.contDiff

lemma pulse_symm (w : ℝ) : conj (𝓕 pulse w) = 𝓕 pulse w := by
  rw [ft,← integral_conj]
  conv_rhs => rw [← integral_neg_eq_self (fun t => wave w t * pulse t) volume]
  simp only [map_mul,wave_conj,pulse,bump.neg,conj_ofReal]

def kernel := conv pulse pulse

lemma kernel_smooth : Smooth kernel := by
  have h := pulse_smooth
  exact ⟨h.compact.convolution _ h.compact,
    h.compact.contDiff_convolution_right _ h.int.locallyIntegrable h.diff⟩

lemma kernel_pos : 0 < (kernel 0).re := by
  have hx : (kernel 0).re = ∫ t, bump t * bump t := by
    rw [kernel,conv_apply]
    simp only [zero_sub,pulse,bump.neg,← ofReal_mul,integral_complex_ofReal,ofReal_re]
  rw [hx]
  refine (bump.continuous.mul bump.continuous).integral_pos_of_hasCompactSupport_nonneg_nonzero
    (bump.hasCompactSupport.mul_right) (fun t => mul_self_nonneg _) (x := 0) ?_
  have h := bump.one_of_mem_closedBall (x := 0) (by simpa using bump.rIn_pos.le)
  simp [h]

lemma kernel_ft (w : ℝ) : 𝓕 kernel w = ↑(‖𝓕 pulse w‖^2) := by
  rw [kernel,ft_conv pulse_smooth.int pulse_smooth.int,Complex.sq_norm,
    ← Complex.mul_conj,pulse_symm]

end
end KWZ.Band
