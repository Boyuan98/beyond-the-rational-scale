import KWZ.FamilyNear
import KWZ.Rigidity

/-! # The same rational gap for all even row lengths at least 58 -/
namespace KWZ.Family
open Filter SimpleGraph Finset Stability Trim
open KWZ.Fixed (gapDenom)
open scoped Classical
noncomputable section

variable {j : ℕ} (hj : Odd j) (hl : 57 ≤ j)

lemma no_window (k a : ℕ) : ¬ Window (trough k) (peak a) := by
  rintro ⟨h₁,h₂⟩
  have hp := trough_pos k
  rcases le_or_gt k a with h|h
  · have hx := trough_strict.monotone h
    change 10*(3*trough a) ≤ 11*trough k at h₂
    omega
  · have hx := trough_strict.monotone (show a+1 ≤ k from h)
    rw [trough_succ] at hx
    change 9*trough k ≤ 10*(3*trough a) at h₁
    omega

lemma tolerance_floor : 1 / (gapDenom:ℝ) ≤ tolerance stretch / 2 := by
  norm_num [tolerance,gapDenom,effort,units,stretch]

include hj hl in
theorem gap_numeric :
    ∃ K, ∀ k ≥ K, 4 * gapDenom * ex j (trough k)^2 + (trough k)^3 ≤
      3 * gapDenom * (trough k)^3 := by
  obtain ⟨N,hN⟩ := eventually_big hj hl (tolerance_pos stretch) (tolerance_small stretch)
  refine ⟨max N (units stretch),fun k hk => ?_⟩
  obtain ⟨hn,hb⟩ := max_le_iff.mp (hk.trans (trough_strict.id_le k))
  have hu : rho j (trough k) ≤ 3 - tolerance stretch / 2 := by
    by_contra! h
    exact no_window k _ (rho_near le_rfl hb (hN _ hn) h).1
  have hv : rho j (trough k) + 1/(gapDenom:ℝ) ≤ 3 := by linarith only [hu,tolerance_floor]
  have hd : 0 < (gapDenom:ℝ) := by unfold gapDenom;positivity
  rw [add_div' _ _ _ hd.ne',div_le_iff₀ hd] at hv
  have hh := mul_le_mul_of_nonneg_right hv
    (show 0 ≤ (trough k:ℝ)^3 by positivity)
  have he := congrArg (fun x : ℝ => x*(gapDenom:ℝ)) (rho_identity (j := j) (trough_pos k))
  have hh' : 4*(gapDenom:ℝ)*(ex j (trough k):ℝ)^2 + (trough k:ℝ)^3 ≤
      3*(gapDenom:ℝ)*(trough k:ℝ)^3 := by linarith only [hh,he]
  exact_mod_cast hh'

include hj hl in
theorem gap : Gap (ex j) := ⟨gapDenom,by unfold gapDenom; positivity,gap_numeric hj hl⟩

include hj hl in
theorem natural_oscillation : Scale (ex j) ∧ Separated (ex j) :=
  ⟨scale_of_gap (ex_mono j) (peak_bound hj) (gap hj hl),
    separated_of_gap (peak_bound hj) (gap hj hl)⟩

include hj hl in
theorem oscillation :
    (H j).IsBipartite ∧ ¬ (H j).IsAcyclic ∧ Goal32 (fun n => extremalNumber n (H j)) := by
  haveI : NeZero j := ⟨by omega⟩
  exact ⟨bipartite _,has_cycle _,asymptotic_interface (ex_mono _) (peak_bound hj)
    ((gap_iff_no_obstruction _).mp (gap hj hl))⟩

end
end KWZ.Family
