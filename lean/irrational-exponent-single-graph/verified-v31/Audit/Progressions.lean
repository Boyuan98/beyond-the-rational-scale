module

public import Mathlib.NumberTheory.LSeries.WeakPNT
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp

/-! Fixed-modulus prime windows. No uniformity in the modulus is asserted. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit
open Filter Topology Finset

def thetaAP (q a : ℕ) (y : ℝ) : ℝ :=
  ∑ p ∈ Ioc 0 ⌊y⌋₊ with p.Prime ∧ p ≡ a [MOD q], Real.log p

theorem prime_window_fixed {q a : ℕ} [NeZero q] (ha : a.Coprime q)
    {c : ℝ} (hc : 0 < c) (hc1 : c < 1) :
    ∀ᶠ y : ℝ in atTop, ∃ p : ℕ, Nat.Prime p ∧ p ≡ a [MOD q] ∧
      c * y < (p : ℝ) ∧ (p : ℝ) ≤ y := by
  let z := (Nat.totient q : ℝ)⁻¹
  have hz : 0 < z := inv_pos.mpr (by exact_mod_cast Nat.totient_pos.mpr (NeZero.pos q))
  have hp : Tendsto (fun y : ℝ => thetaAP q a y / y) atTop (𝓝 z) :=
    Chebyshev.tendsto_sum_log_prime_modEq_div_atTop ha
  have hpc : Tendsto (fun y : ℝ => thetaAP q a (c * y) / (c * y)) atTop (𝓝 z) :=
    hp.comp (tendsto_id.const_mul_atTop hc)
  have limit := hp.sub (hpc.const_mul c)
  have hpos : 0 < z - c * z := sub_pos.mpr (mul_lt_of_lt_one_left hz hc1)
  filter_upwards [limit.eventually_const_lt hpos, eventually_gt_atTop (0 : ℝ)] with y hy hy0
  have hgt : thetaAP q a (c*y) < thetaAP q a y := by
    change 0 < thetaAP q a y / y - c * (thetaAP q a (c * y) / (c * y)) at hy
    field_simp at hy
    rw [mul_comm c y]
    linarith
  by_contra! hnone
  apply hgt.ne
  unfold thetaAP
  apply Finset.sum_congr _ (fun _ _ => rfl)
  ext p
  simp only [mem_filter, mem_Ioc, Nat.le_floor_iff hy0.le, Nat.le_floor_iff (mul_pos hc hy0).le]
  have hcy : c*y ≤ y := mul_le_of_le_one_left hy0.le hc1.le
  constructor
  · rintro ⟨⟨hp0,hpc'⟩,hp1⟩
    exact ⟨⟨hp0,hpc'.trans hcy⟩,hp1⟩
  · rintro ⟨⟨hp0,hpy⟩,hpp,hpa⟩
    exact ⟨⟨hp0,le_of_not_gt (fun h => (hnone p hpp hpa h).not_ge hpy)⟩,hpp,hpa⟩

theorem half_window_fixed {s : ℕ} (hs : 0 < s) (p₀ : ℕ) :
    ∀ᶠ y : ℝ in atTop, ∃ p : ℕ, p₀ < p ∧ Nat.Prime p ∧ p ≡ 1 [MOD s] ∧
      y / 2 < (p : ℝ) ∧ (p : ℝ) ≤ y := by
  let : NeZero s := ⟨hs.ne'⟩
  filter_upwards [prime_window_fixed (Nat.coprime_one_left s) (c := 1/2)
    (by norm_num) (by norm_num), eventually_ge_atTop (2 * (p₀ : ℝ))] with y hy hy'
  obtain ⟨p,hp,hcong,hdl,hdu⟩ := hy
  exact ⟨p, by exact_mod_cast (show (p₀ : ℝ) < p by linarith),hp,hcong,by linarith,hdu⟩

end Turaudit
