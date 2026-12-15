import KWZ.Pole

/-! # Limits of the principal part -/
namespace KWZ.Band
open Real Complex MeasureTheory Filter Topology Set
open scoped FourierTransform Real
noncomputable section
variable {g : ℝ → ℂ}

lemma side_at_zero (t : ℝ) : ContinuousAt (fun σ => side σ t) 0 := by
  by_cases ht : 0 < t
  · simp only [side,indicator_of_mem (mem_Ioi.mpr ht)]
    fun_prop
  · simp [side,ht,Set.indicator_of_notMem]
    exact continuousAt_const

lemma main_zero (h : Smooth g) (y : ℝ) :
    Tendsto (fun σ => mainTerm g σ y) (𝓝[>] 0) (𝓝 (mainTerm g 0 y)) := by
  unfold mainTerm
  refine tendsto_integral_filter_of_dominated_convergence (fun t => ‖𝓕 g t‖) ?_ ?_ h.transform.norm ?_
  · filter_upwards with σ
    exact ((side_meas σ).comp (measurable_id.add_const y)).aestronglyMeasurable.mul
      h.transform.aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin] with σ hσ
    filter_upwards with t
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (side_norm (le_of_lt hσ) _)
  · filter_upwards with t
    exact ((side_at_zero (t+y)).tendsto.mono_left nhdsWithin_le_nhds).mul_const _

lemma main_limit (h : Smooth g) : Tendsto (mainTerm g 0) atTop (𝓝 (g 0)) := by
  rw [← h.area]
  unfold mainTerm
  refine tendsto_integral_filter_of_dominated_convergence (fun t => ‖𝓕 g t‖) ?_ ?_ h.transform.norm ?_
  · filter_upwards with y
    exact ((side_meas 0).comp (measurable_id.add_const y)).aestronglyMeasurable.mul
      h.transform.aestronglyMeasurable
  · filter_upwards with y
    filter_upwards with t
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (side_norm le_rfl _)
  · filter_upwards with t
    apply tendsto_nhds_of_eventually_eq
    filter_upwards [eventually_gt_atTop (-t)] with y hy
    simp [side,indicator_of_mem (mem_Ioi.mpr (show 0 < t+y by linarith))]

lemma pole_int (h : Smooth g) {σ : ℝ} (hs : 0 < σ) (y : ℝ) :
    Integrable (fun u => (1 / line σ u) * modulate (-y) g u) := by
  have hc : Continuous (fun u => 1 / line σ u) := by
    refine continuous_const.div (by unfold line;fun_prop) ?_
    intro u he
    have hh := line_re σ u
    rw [he,zero_re] at hh
    exact hs.ne hh
  exact (hc.mul ((wave_cont _).mul h.diff.continuous)).integrable_of_hasCompactSupport
    (h.compact.mul_left.mul_left)

end
end KWZ.Band
