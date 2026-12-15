import KWZ.Shell

/-!
# Odd prime powers in multiplicative intervals
All constants in this step are independent of the graph.
-/
namespace KWZ.Band
open Real Filter Topology
noncomputable section

theorem odd_powers {d : ℝ} (hd : 0 < d) (hd' : d < 1) :
    ∀ᶠ x : ℝ in atTop, ∃ q : ℕ, IsPrimePow q ∧ Odd q ∧ d*x < (q:ℝ) ∧ (q:ℝ) < x := by
  obtain ⟨g,R,h⟩ := test_exists
  let b := 2*R / (-Real.log d)
  have hl := Real.log_neg hd hd'
  have hr := h.radius
  have hb : 0 < b := div_pos (by positivity) (neg_pos.mpr hl)
  have he : b*(-Real.log d) = 2*R := div_mul_cancel₀ _ (by linarith)
  have ht : Tendsto (fun x => b*Real.log x - R) atTop atTop := by
    rw [tendsto_atTop]
    intro a
    filter_upwards [(Real.tendsto_log_atTop.const_mul_atTop hb).eventually
      (eventually_ge_atTop (a+R))] with x hx
    exact le_sub_iff_add_le.mpr hx
  filter_upwards [ht.eventually (in_band h hb),eventually_gt_atTop (0:ℝ)] with x hq hx
  obtain ⟨q,hp,ho,hu⟩ := hq
  have hpos : 0 < (q:ℝ) := by
    obtain ⟨u,hu⟩ := ho
    exact_mod_cast (by omega : 0 < q)
  rw [abs_lt] at hu
  refine ⟨q,hp,ho,(Real.log_lt_log_iff (by positivity) hpos).mp ?_,
    (Real.log_lt_log_iff hpos hx).mp ?_⟩
  · rw [Real.log_mul hd.ne' hx.ne']
    apply lt_of_mul_lt_mul_left _ hb.le
    linarith only [hu.1,he]
  · apply lt_of_mul_lt_mul_left _ hb.le
    linarith only [hu.2]

end
end KWZ.Band
