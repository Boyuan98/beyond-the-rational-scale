import KWZ.TernaryGraph
import KWZ.ThinLimit

/-! # An explicit gap from direct reversal on the four-step word -/
namespace KWZ
open SimpleGraph Finset Stability Filter Codegree Uniform
noncomputable section

abbrev directDenom : ℕ := 2*10^55
def directGap : ℝ := 1/(16*10^55)

lemma direct_const : testTol minimumL/2 = 1/(directDenom:ℝ) := by
  norm_num [testTol,testScale,minimumL,directDenom]

namespace Family
variable {m : ℕ} (hm : Odd m) (hl : 57 ≤ m)

include hm hl in
theorem direct_numeric : ∃ K, ∀ k ≥ K,
    4*directDenom*ex m (trough k)^2 + (trough k)^3 ≤ 3*directDenom*(trough k)^3 := by
  haveI : NeZero m := ⟨by omega⟩
  obtain ⟨N,hN⟩ := eventually_big hm hl (testTol_pos (L := minimumL) le_rfl)
    (testTol_small le_rfl)
  refine ⟨max N minimumL,fun k hk => ?_⟩
  obtain ⟨hn,hb⟩ := max_le_iff.mp (hk.trans (trough_strict.id_le k))
  have hn' := trough_pos k
  haveI : NeZero (trough k) := ⟨hn'.ne'⟩
  obtain ⟨G,inst,hg⟩ := exists_isExtremal_free (V := Fin (trough k)) (H_ne_bot m)
  have hv : arcs G^2 + testTol minimumL/2 * (size (Fin (trough k)))^3 <
      3 * (size (Fin (trough k)))^3 := by
    by_contra! hv
    obtain ⟨F,_,_,K,g,f,U,φ,_,⟨i,hi⟩,hc,_⟩ :=
      (hN _ hn).ternary (X := Fin (trough k)) (by rw [size,Fintype.card_fin,← Trim.root_order])
        le_rfl (by rwa [Fintype.card_fin]) hg.prop hv
    rw [Fintype.card_fin,hi] at hc
    exact no_window k i hc.1
  rw [arcs_edges,card_edgeFinset_of_isExtremal_free hg,size,Fintype.card_fin,direct_const] at hv
  have hd : 0 < (directDenom:ℝ) := by unfold directDenom;positivity
  change (2*(ex m (trough k):ℝ))^2 + 1/(directDenom:ℝ) * (trough k:ℝ)^3 <
    3 * (trough k:ℝ)^3 at hv
  field_simp at hv
  have hh : 4*(directDenom:ℝ)*(ex m (trough k):ℝ)^2 + (trough k:ℝ)^3 ≤
      3*(directDenom:ℝ)*(trough k:ℝ)^3 := by
    linarith only [hv]
  exact_mod_cast hh

include hm hl in
theorem direct_gap : Gap (ex m) := ⟨directDenom,by unfold directDenom; positivity,direct_numeric hm hl⟩

include hm hl in
theorem direct_no_peak : ¬ Thin.PeakGraphs (H m) := by
  haveI : NeZero m := ⟨by omega⟩
  exact (Thin.gap_iff_no_peak (H_ne_bot m)).mp (direct_gap hm hl)

include hm hl in
theorem direct_goal : (H m).IsBipartite ∧ ¬ (H m).IsAcyclic ∧ Goal32 (ex m) := by
  haveI : NeZero m := ⟨by omega⟩
  exact ⟨bipartite _,has_cycle _,asymptotic_interface (ex_mono _) (peak_bound hm)
    ((gap_iff_no_obstruction _).mp (direct_gap hm hl))⟩

open KWZ.Fixed (high high_eq high_pos high_small)
lemma direct_real (c : ℝ) (hc : 0 ≤ c)
    (h : 4*(directDenom:ℝ)*c^2 + 1 ≤ 3*(directDenom:ℝ)) : c ≤ high - directGap := by
  have hp : 0 < (directDenom:ℝ) := by unfold directDenom;positivity
  have hl' : 4*c^2 + 1/(directDenom:ℝ) ≤ 3 := by
    rw [add_div' _ _ _ hp.ne',div_le_iff₀ hp]
    linarith only [h]
  have hh : c ≤ high := (sq_le_sq₀ hc high_pos.le).mp (by
    linarith only [hl',high_eq,one_div_pos.mpr hp])
  have ht := mul_nonneg (sub_nonneg.mpr hh)
    (sub_nonneg.mpr (show high+c ≤ 2 by linarith only [high_small,hh]))
  rw [show directGap = (1/(directDenom:ℝ))/8 by norm_num [directGap,directDenom]]
  linarith only [ht,hl',high_eq]

include hm hl in
theorem direct_even :
    ∀ᶠ k in atTop, coeff (ex m) (trough k) ≤ Real.sqrt 3/2 - directGap := by
  obtain ⟨K,hK⟩ := direct_numeric hm hl
  filter_upwards [eventually_ge_atTop K] with k hk
  have hp : 0 < (trough k:ℝ) := by exact_mod_cast trough_pos k
  apply direct_real _ (coeff_nn (m := m) _)
  rw [coeff_sq,← mul_div_assoc,div_add_one (by positivity),div_le_iff₀ (by positivity)]
  exact_mod_cast hK _ hk

include hm hl in
theorem direct_liminf : liminf (coeff (ex m)) atTop ≤ Real.sqrt 3/2 - directGap := by
  rw [liminf_eq]
  apply csSup_le
  · exact ⟨0,Eventually.of_forall coeff_nn⟩
  · intro b hb
    obtain ⟨k,hk,hu⟩ := ((trough_strict.tendsto_atTop.eventually hb).and (direct_even hm hl)).exists
    exact hk.trans hu
end Family

theorem direct_uniform {ℓ : ℕ} (he : Even ℓ) (hl : 58 ≤ ℓ) :
    liminf (fun n => (extremalNumber n (forbidden ℓ):ℝ) / (n:ℝ)^((3:ℝ)/2))
        atTop ≤ Real.sqrt 3/2 - 1/(16*10^55) ∧
    ∃ K : ℕ, ∀ k ≥ K,
      (extremalNumber (3^(2*k)) (forbidden ℓ):ℝ) / (3:ℝ)^(3*k) ≤ Real.sqrt 3/2 - 1/(16*10^55) ∧
      4*(2*10^55)*extremalNumber (3^(2*k)) (forbidden ℓ)^2 + (3^(2*k))^3 ≤
        3*(2*10^55)*(3^(2*k))^3 := by
  obtain ⟨ho,hm⟩ := length_params he hl
  obtain ⟨K,hK⟩ := eventually_atTop.mp (Family.direct_even ho hm)
  obtain ⟨J,hJ⟩ := Family.direct_numeric ho hm
  refine ⟨Family.direct_liminf ho hm,max K J,fun k hk => ?_⟩
  rw [← trough_power,← trough_size]
  exact ⟨hK _ (max_le_iff.mp hk).1,hJ _ (max_le_iff.mp hk).2⟩

end
end KWZ
