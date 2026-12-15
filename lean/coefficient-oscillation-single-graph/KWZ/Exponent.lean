import KWZ.AllEven

/-! # No real exponent admits a positive asymptotic coefficient -/
namespace KWZ
open SimpleGraph Filter Topology
noncomputable section

def slope (f : ℕ → ℕ) (n : ℕ) := Real.log (f n) / Real.log n

lemma log_control {f : ℕ → ℕ} {a C D : ℝ} (hc : 0 < C)
    (h : ∀ᶠ n : ℕ in atTop, C * (n:ℝ)^a ≤ f n ∧ (f n:ℝ) ≤ D * (n:ℝ)^a) :
    Tendsto (slope f) atTop (𝓝 a) := by
  have ht : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have limit (r : ℝ) : Tendsto (fun n : ℕ => Real.log r / Real.log n + a) atTop (𝓝 a) := by
    simpa only [zero_add] using ((tendsto_const_nhds (x := Real.log r)).div_atTop ht).add_const a
  have hh : ∀ᶠ n : ℕ in atTop, Real.log C / Real.log n + a ≤ slope f n ∧
      slope f n ≤ Real.log D / Real.log n + a := by
    filter_upwards [h,eventually_gt_atTop 1] with n hn h₁
    have h₂ : (1:ℝ) < n := by exact_mod_cast h₁
    have hp : 0 < (n:ℝ) := by linarith
    have hv : 0 < C * (n:ℝ)^a := by positivity
    have hf := hv.trans_le hn.1
    have hd : 0 < D := pos_of_mul_pos_left (hf.trans_le hn.2) (by positivity)
    have hl := Real.log_le_log hv hn.1
    have hu := Real.log_le_log hf hn.2
    rw [Real.log_mul hc.ne' (by positivity),Real.log_rpow hp] at hl
    rw [Real.log_mul hd.ne' (by positivity),Real.log_rpow hp] at hu
    have ht' := Real.log_pos h₂
    unfold slope
    constructor
    · rw [← le_sub_iff_add_le',← sub_div,le_div_iff₀ ht']
      linarith only [hl]
    · rw [← sub_le_iff_le_add',← sub_div,div_le_iff₀ ht']
      linarith only [hu]
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' (limit C) (limit D)
    (hh.mono fun _ q => q.1) (hh.mono fun _ q => q.2)

lemma Scale.slope_limit {f : ℕ → ℕ} (h : Scale f) : Tendsto (slope f) atTop (𝓝 (3/2)) := by
  obtain ⟨N,hN⟩ := h
  apply log_control (C := 1/54) (D := 27) (by norm_num)
  filter_upwards [eventually_ge_atTop N] with n hn
  change (1/54:ℝ) * size32 n ≤ f n ∧ (f n:ℝ) ≤ 27 * size32 n
  have hl : (n:ℝ)^3 ≤ 4*9^3*(f n:ℝ)^2 := by exact_mod_cast (hN _ hn).1
  have hu : 4*(f n:ℝ)^2 ≤ 3*9^3*(n:ℝ)^3 := by exact_mod_cast (hN _ hn).2
  have hz := size32_nonneg n
  constructor
  · apply (sq_le_sq₀ (by positivity) (by positivity)).mp
    rw [mul_pow,size32_sq]
    linarith only [hl]
  · apply (sq_le_sq₀ (by positivity) (by positivity)).mp
    rw [mul_pow,size32_sq]
    linarith only [hu,show 0 ≤ (n:ℝ)^3 by positivity]

theorem slope_limit {ℓ : ℕ} (he : Even ℓ) (hl : 58 ≤ ℓ) :
    Tendsto (fun n : ℕ => Real.log (extremalNumber n (forbidden ℓ)) / Real.log n)
      atTop (𝓝 (3/2)) :=
  (Family.natural_oscillation (length_params he hl).1 (length_params he hl).2).1.slope_limit

theorem no_leading_coefficient {ℓ : ℕ} (he : Even ℓ) (hl : 58 ≤ ℓ) :
    ¬ ∃ a c : ℝ, 0 < c ∧ Tendsto (fun n : ℕ =>
      (extremalNumber n (forbidden ℓ):ℝ)/(n:ℝ)^a) atTop (𝓝 c) := by
  rintro ⟨a,c,hc,h⟩
  have hs : Tendsto (slope (fun n => extremalNumber n (forbidden ℓ))) atTop (𝓝 a) := by
    apply log_control (C := c/2) (D := c+1) (by positivity)
    filter_upwards [h.eventually (Ioo_mem_nhds (show c/2 < c by linarith)
      (show c < c+1 by linarith)),eventually_gt_atTop 0] with n hn h₀
    have hp : 0 < (n:ℝ)^a := by positivity
    exact ⟨(le_div_iff₀ hp).mp hn.1.le,(div_le_iff₀ hp).mp hn.2.le⟩
  have ha := tendsto_nhds_unique hs (slope_limit he hl)
  rw [ha] at h
  exact (all_even_oscillation he hl).2.2.2 ⟨c,h⟩

end
end KWZ
