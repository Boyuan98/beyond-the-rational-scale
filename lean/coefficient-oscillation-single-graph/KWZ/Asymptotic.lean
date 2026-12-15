import KWZ.Arithmetic
import Mathlib.Analysis.Asymptotics.Theta
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp

/-! Real-valued interpretation of the two purely arithmetic certificates. -/

namespace KWZ
open Filter Asymptotics

noncomputable def size32 (n : ℕ) : ℝ := (n : ℝ) ^ ((3:ℝ)/2)
noncomputable def coeff (f : ℕ → ℕ) (n : ℕ) : ℝ := (f n : ℝ) / size32 n

lemma size32_sq (n : ℕ) : (size32 n)^2 = (n : ℝ)^3 := by
  unfold size32
  rw [← Real.rpow_mul_natCast (Nat.cast_nonneg n)]
  norm_num

lemma size32_nonneg (n : ℕ) : 0 ≤ size32 n := Real.rpow_nonneg (by positivity) _

lemma coeff_sq (f : ℕ → ℕ) (n : ℕ) :
    (coeff f n)^2 = (f n : ℝ)^2 / (n : ℝ)^3 := by
  rw [coeff, div_pow, size32_sq]

theorem Scale.theta {f : ℕ → ℕ} (h : Scale f) :
    (fun n => (f n : ℝ)) =Θ[atTop] size32 := by
  obtain ⟨N,hN⟩ := h
  constructor
  · apply IsBigO.of_bound 27
    filter_upwards [eventually_ge_atTop N] with n hn
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (size32_nonneg _)]
    have hn' : 4 * (f n : ℝ)^2 ≤ 3 * 9^3 * (n : ℝ)^3 := by exact_mod_cast (hN n hn).2
    apply (sq_le_sq₀ (Nat.cast_nonneg _) (mul_nonneg (by norm_num) (size32_nonneg n))).mp
    rw [mul_pow, size32_sq]
    nlinarith [show 0 ≤ (n : ℝ)^3 by positivity]
  · apply IsBigO.of_bound 54
    filter_upwards [eventually_ge_atTop N] with n hn
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (size32_nonneg _)]
    have hn' : (n : ℝ)^3 ≤ 4 * 9^3 * (f n : ℝ)^2 := by exact_mod_cast (hN n hn).1
    apply (sq_le_sq₀ (size32_nonneg _) (by positivity)).mp
    rw [mul_pow, size32_sq]
    linarith only [hn']

theorem Separated.not_tendsto {f : ℕ → ℕ} (h : Separated f) (a : ℝ) :
    ¬ Tendsto (coeff f) atTop (nhds a) := by
  obtain ⟨d,hd,K,hK⟩ := h
  intro hlim
  let b : ℝ := 8 * d * a^2
  have hseq : Tendsto (fun n => 8 * (d:ℝ) * (coeff f n)^2) atTop (nhds b) :=
    tendsto_const_nhds.mul (hlim.pow 2)
  have lower : 6 * (d:ℝ) ≤ b + 1 := by
    apply ge_of_tendsto ((hseq.comp peak_strict.tendsto_atTop).add_const 1)
    filter_upwards [eventually_ge_atTop K] with k hk
    change 6 * (d:ℝ) ≤ 8 * (d:ℝ) * (coeff f (peak k))^2 + 1
    have hn : 0 < (peak k : ℝ) := by exact_mod_cast peak_pos k
    rw [coeff_sq, ← mul_div_assoc, div_add_one (by positivity), le_div_iff₀ (by positivity)]
    exact_mod_cast (hK k hk).1
  have upper : b + 2 ≤ 6 * (d:ℝ) := by
    apply le_of_tendsto ((hseq.comp trough_strict.tendsto_atTop).add_const 2)
    filter_upwards [eventually_ge_atTop K] with k hk
    change 8 * (d:ℝ) * (coeff f (trough k))^2 + 2 ≤ 6 * (d:ℝ)
    have hn : 0 < (trough k : ℝ) := by exact_mod_cast trough_pos k
    rw [coeff_sq, ← mul_div_assoc, div_add' _ _ _ (by positivity), div_le_iff₀ (by positivity)]
    exact_mod_cast (hK k hk).2
  linarith

def Goal32 (f : ℕ → ℕ) : Prop :=
  ((fun n => (f n : ℝ)) =Θ[atTop] (fun n => (n : ℝ)^((3:ℝ)/2))) ∧
  ¬ ∃ a : ℝ, Tendsto (fun n => (f n : ℝ) / (n : ℝ)^((3:ℝ)/2)) atTop (nhds a)

theorem asymptotic_interface {f : ℕ → ℕ} (hm : Monotone f) (hp : PeakBound f)
    (h : ¬ Obstruction f) : Goal32 f := by
  obtain ⟨hs, ht⟩ := arithmetic_interface hm hp h
  exact ⟨hs.theta, fun ⟨a, ha⟩ => ht.not_tendsto a ha⟩

end KWZ
