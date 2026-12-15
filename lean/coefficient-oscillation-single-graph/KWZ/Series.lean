import KWZ.Boundary

/-! # An absolutely convergent integral of the odd von Mangoldt series -/
namespace KWZ.Band
open Real Complex MeasureTheory Filter Topology ArithmeticFunction.vonMangoldt
open scoped FourierTransform Real
noncomputable section

def amp (b σ : ℝ) (n : ℕ) : ℝ := weight n * Real.exp (-Real.log n * (1+b*σ))
def freq (b : ℝ) (n : ℕ) : ℝ := b*Real.log n

lemma amp_nn (b σ : ℝ) (n : ℕ) : 0 ≤ amp b σ n :=
  mul_nonneg (residueClass_nonneg _ _) (Real.exp_pos _).le

lemma amp_id (b σ u : ℝ) (n : ℕ) :
    LSeries.term (fun n => (weight n:ℂ)) (point b σ u) n =
      (amp b σ n:ℂ) * wave (freq b n) u := by
  by_cases hn : n = 0
  · subst n
    simp [amp,weight]
  rw [LSeries.term_of_ne_zero hn,Complex.cpow_def_of_ne_zero (by exact_mod_cast hn),
    div_eq_mul_inv,← Complex.exp_neg,amp,ofReal_mul,ofReal_exp,wave,mul_assoc,← Complex.exp_add]
  congr 2
  unfold point line freq
  push_cast
  ring

variable {b σ : ℝ} {g : ℝ → ℂ}

lemma amp_sum (hb : 0 < b) (hs : 0 < σ) : Summable (amp b σ) := by
  have ht : 1 < (point b σ 0).re := by rw [point_re];simp [mul_pos hb hs]
  have hh : LSeriesSummable (fun n => (weight n:ℂ)) (point b σ 0) :=
    LSeriesSummable_of_abscissaOfAbsConv_lt_re
      ((abscissaOfAbsConv_residueClass_le_one (1:ZMod 2)).trans_lt (by exact_mod_cast ht))
  unfold LSeriesSummable at hh
  apply hh.norm.congr
  intro n
  rw [amp_id,norm_mul,wave_norm,mul_one,Complex.norm_real,Real.norm_of_nonneg (amp_nn _ _ _)]

def weighted (g : ℝ → ℂ) (b σ y : ℝ) :=
  ∫ u, series (point b σ u) * modulate (-y) g u

theorem expansion (hg : Smooth g) (hb : 0 < b) (hs : 0 < σ) (y : ℝ) :
    HasSum (fun n => (amp b σ n:ℂ) * 𝓕 g (freq b n - y)) (weighted g b σ y) := by
  let F := fun n : ℕ => fun u : ℝ => (amp b σ n:ℂ) * modulate (freq b n - y) g u
  have hi (n : ℕ) : Integrable (F n) :=
    (modulate_int hg.int _).const_mul _
  have hc : Summable (fun n => ∫ u, ‖F n u‖) := by
    apply ((amp_sum hb hs).mul_right (∫ u, ‖g u‖)).congr
    intro n
    simp only [F,modulate,norm_mul,wave_norm,one_mul,Complex.norm_real,
      Real.norm_of_nonneg (amp_nn _ _ _),integral_const_mul]
  have hu := hasSum_integral_of_summable_integral_norm hi hc
  have ht (n : ℕ) : (∫ u, F n u) = (amp b σ n:ℂ) * 𝓕 g (freq b n - y) := by
    rw [ft,← integral_const_mul]
    rfl
  have he (u : ℝ) : (∑' n, F n u) = series (point b σ u) * modulate (-y) g u := by
    rw [series,LSeries,← tsum_mul_right]
    apply tsum_congr
    intro n
    rw [amp_id]
    simp only [F,modulate,sub_eq_add_neg,wave_freq,mul_assoc]
  simp_rw [ht,he] at hu
  exact hu

end
end KWZ.Band
