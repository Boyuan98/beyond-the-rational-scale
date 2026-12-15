import KWZ.FurediField
import KWZ.DensePower
import KWZ.FamilyPeak
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! # An all-orders lower bound for the lower limit -/
namespace KWZ.Two
open Real Filter Topology
noncomputable section

def radius (n : ℕ) : ℝ := Real.sqrt (2*n)

lemma radius_sq (n : ℕ) : radius n ^ 2 = 2*(n:ℝ) := Real.sq_sqrt (by positivity)

lemma radius_cube (n : ℕ) : radius n ^ 3 = 2 * Real.sqrt 2 * size32 n := by
  have ha : 0 ≤ radius n := Real.sqrt_nonneg _
  apply (sq_eq_sq₀ (by positivity) (mul_nonneg (by positivity) (size32_nonneg _))).mp
  rw [pow_right_comm,radius_sq,mul_pow,mul_pow,mul_pow,size32_sq,Real.sq_sqrt (by norm_num)]
  ring

lemma radius_limit : Tendsto radius atTop atTop := by
  have ht : Tendsto (fun n : ℕ => 2*(n:ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num)
  unfold radius
  simpa only [Function.comp_def,Real.sqrt_eq_rpow] using
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/2)).comp ht

lemma good_size {r : ℝ} (hr : 0 < r) (hu : r < 1) :
    ∀ᶠ n : ℕ in atTop, ∃ q : ℕ, IsPrimePow q ∧ Odd q ∧ q^2 ≤ 2*n ∧
      r*radius n ≤ (↑(q-2):ℝ) := by
  let d := (1+r)/2
  have hd : 0 < d := by unfold d;positivity
  have ht : r < d := by unfold d;linarith
  have hh : d < 1 := by unfold d;linarith
  filter_upwards [radius_limit.eventually (Band.odd_powers hd hh),
    (radius_limit.const_mul_atTop (sub_pos.mpr ht)).eventually (eventually_ge_atTop 2)]
    with n hn hlarge
  obtain ⟨q,hp,ho,hq,hq'⟩ := hn
  refine ⟨q,hp,ho,?_,?_⟩
  · have h := (pow_le_pow_left₀ (by positivity) hq'.le 2).trans_eq (radius_sq _)
    exact_mod_cast h
  · have hl : r * radius n ≤ (q:ℝ) - 2 := by linarith only [hlarge,hq]
    have ht' : (2:ℝ) ≤ q := by linarith only [hl,mul_nonneg hr.le (show 0 ≤ radius n from Real.sqrt_nonneg _)]
    have hu' : 2 ≤ q := by exact_mod_cast ht'
    rw [Nat.cast_sub hu',Nat.cast_ofNat]
    exact hl

variable {m : ℕ}

theorem lower_eventually [NeZero m] {r : ℝ} (hr : 0 < r) (hu : r < 1) :
    ∀ᶠ n in atTop, r^3 * (Real.sqrt 2 / 2) ≤ coeff (Family.ex m) n := by
  filter_upwards [good_size hr hu,eventually_gt_atTop 0] with n hn hpos
  obtain ⟨q,hp,ho,hq,hq'⟩ := hn
  have he : (↑(q-2):ℝ)^3 ≤ 4*(Family.ex m n:ℝ) := by exact_mod_cast bound (m := m) hp ho hq
  have hh := (pow_le_pow_left₀ (mul_nonneg hr.le (show 0 ≤ radius n from Real.sqrt_nonneg _)) hq' 3).trans he
  rw [mul_pow,radius_cube] at hh
  rw [coeff,le_div_iff₀ (by unfold size32;positivity)]
  linarith only [hh]

theorem lower_limit (hm : Odd m) (hl : 57 ≤ m) :
    1 / Real.sqrt 2 ≤ liminf (coeff (Family.ex m)) atTop := by
  haveI : NeZero m := ⟨by omega⟩
  have hb := Family.coeff_above hm hl (show Fixed.high < Fixed.high+1 by linarith)
  have he : Tendsto (fun r : ℝ => r^3 * (Real.sqrt 2 / 2)) (𝓝[<] 1) (𝓝 (1 / Real.sqrt 2)) := by
    have hid : Tendsto (fun r : ℝ => r) (𝓝[<] 1) (𝓝 1) := nhdsWithin_le_nhds
    have hw : 1 / Real.sqrt 2 = Real.sqrt 2 / 2 := by
      rw [div_eq_div_iff (by positivity) (by positivity),← sq,Real.sq_sqrt (by norm_num),one_mul]
    simpa only [one_pow,one_mul,hw] using (hid.pow 3).mul_const (Real.sqrt 2/2)
  apply le_of_tendsto he
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds zero_lt_one)]
    with r hu hr
  exact le_liminf_of_le
    (isCoboundedUnder_ge_of_eventually_le _ (hb.mono fun _ h => h.le))
    (lower_eventually hr hu)

end
end KWZ.Two
