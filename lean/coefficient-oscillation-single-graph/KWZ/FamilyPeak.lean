import KWZ.FamilyPeakBound
import KWZ.Peak

/-! # The exact peak and its sequence criterion for the whole family -/
namespace KWZ.Family
open KWZ.Fixed (high high_pos high_eq)
open Asymptotics Filter SimpleGraph
noncomputable section

variable {m : ℕ} (hm : Odd m) (hlong : 57 ≤ m)

lemma coeff_nn (n : ℕ) : 0 ≤ coeff (ex m) n :=
  div_nonneg (Nat.cast_nonneg _) (size32_nonneg _)

lemma to_rho {a : ℕ → ℕ} :
    Tendsto (fun i => coeff (ex m) (a i)) atTop (nhds high) ↔
    Tendsto (fun i => rho m (a i)) atTop (nhds 3) := by
  constructor
  · intro h
    have ht := (h.pow 2).const_mul 4
    rw [high_eq] at ht
    exact ht
  · intro h
    have ht := h.sqrt.div_const 2
    have he (n : ℕ) : Real.sqrt (rho m n) / 2 = coeff (ex m) n := by
      rw [rho,show 4 * coeff (ex m) n ^2 = (2*coeff (ex m) n)^2 by ring,
        Real.sqrt_sq (mul_nonneg (by norm_num) (coeff_nn (m := m) n))]
      ring
    simp only [he] at ht
    exact ht

include hm hlong in
theorem tendsto_peak :
    Tendsto (fun k => coeff (ex m) (peak k)) atTop (nhds (Real.sqrt 3/2)) := by
  apply to_rho.mpr
  apply rho_peak (j := id) hm hlong peak_strict.tendsto_atTop
  apply tendsto_nhds_of_eventually_eq
  exact Eventually.of_forall fun k => div_self (by exact_mod_cast (peak_pos k).ne')

include hm hlong in
theorem peak_iff_ratio {a : ℕ → ℕ} (ha : Tendsto a atTop atTop) :
    Tendsto (fun i => coeff (ex m) (a i)) atTop (nhds (Real.sqrt 3/2)) ↔
      ∃ k : ℕ → ℕ, Tendsto (fun i => (a i:ℝ)/peak (k i)) atTop (nhds 1) := by
  rw [← show high = Real.sqrt 3/2 from rfl,to_rho]
  exact ⟨fun h => ⟨fun i => Stability.nearest (a i),near_sequence hm hlong ha h⟩,
    fun ⟨_,h⟩ => rho_peak hm hlong ha h⟩

include hm hlong in
theorem peak_iff {a : ℕ → ℕ} (ha : Tendsto a atTop atTop) :
    Tendsto (fun i => (extremalNumber (a i) (H m):ℝ)/(a i:ℝ)^((3:ℝ)/2))
      atTop (nhds (Real.sqrt 3/2)) ↔
    ∃ j : ℕ → ℕ, (∀ i, 0 < j i) ∧
      (fun i => (a i:ℝ)) ~[atTop] (fun i => (3:ℝ)^(2*j i-1)) := by
  apply (peak_iff_ratio hm hlong ha).trans
  constructor
  · rintro ⟨k,hk⟩
    refine ⟨fun i => k i + 1,fun i => Nat.succ_pos _,?_⟩
    apply (isEquivalent_iff_tendsto_one (Eventually.of_forall (fun _ => by positivity))).mpr
    have he (i : ℕ) : (3:ℝ)^(2*(k i+1)-1) = peak (k i) := by
      rw [peak_power,show 2*(k i+1)-1 = 2*k i+1 by omega]
      norm_cast
    simpa only [Pi.div_apply,he] using hk
  · rintro ⟨j,hj,h⟩
    have hr := (isEquivalent_iff_tendsto_one (Eventually.of_forall (fun _ => by positivity))).mp h
    refine ⟨fun i => j i - 1,?_⟩
    have he (i : ℕ) : (peak (j i - 1):ℝ) = 3^(2*j i-1) := by
      have hp := hj i
      rw [peak_power, show 2*(j i-1)+1 = 2*j i-1 by omega]
      norm_cast
    simpa only [Pi.div_apply,he] using hr

include hm hlong in
lemma coeff_above {b : ℝ} (hb : high < b) : ∀ᶠ n in atTop, coeff (ex m) n < b := by
  have hu : 3 < 4*b^2 := by
    rw [← high_eq]
    exact mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hb high_pos.le (by decide)) (by norm_num)
  filter_upwards [rho_upper hm hlong hu] with n hn
  unfold rho at hn
  exact (sq_lt_sq₀ (coeff_nn (m := m) n) (high_pos.trans hb).le).mp (by linarith only [hn])

include hm hlong in
theorem upper_limit : limsup (coeff (ex m)) atTop = Real.sqrt 3 / 2 := by
  let S := {b : ℝ | ∀ᶠ n in atTop, coeff (ex m) n ≤ b}
  change sInf S = high
  have hl (b : ℝ) (hb : b ∈ S) : high ≤ b :=
    le_of_tendsto (tendsto_peak hm hlong) (peak_strict.tendsto_atTop.eventually hb)
  have hu (b : ℝ) (hb : high < b) : b ∈ S :=
    (coeff_above hm hlong hb).mono fun _ h => h.le
  have he : S.Nonempty := ⟨high+1,hu _ (by linarith)⟩
  have hd : BddBelow S := ⟨high,fun b => hl b⟩
  apply le_antisymm _ (le_csInf he (fun b => hl b))
  by_contra! hc
  obtain ⟨b,hb,hb'⟩ := exists_between hc
  exact hb'.not_ge (csInf_le hd (hu b hb))

end
end KWZ.Family
