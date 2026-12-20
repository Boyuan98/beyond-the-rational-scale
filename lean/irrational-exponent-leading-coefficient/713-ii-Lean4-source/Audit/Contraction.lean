module

public import Audit.Blocks

/-! The contraction in the induction removing the maximum-degree restriction.
No selection of record-breaking orders is needed. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Cap
open Filter Real

def cap (n : ℕ) (d : ℝ) := ⌊(n : ℝ)^d⌋₊

theorem floor_estimate {a d q : ℝ} (hd : 0 < d) (ha : a < 1+d) (hq : 0 < q) :
    ∀ᶠ n : ℕ in atTop, ∀ s : ℕ, (s : ℝ) * cap n d ≤ 8 * (n : ℝ)^a →
      (s : ℝ)*q ≤ n := by
  have t₁ := (tendsto_rpow_atTop hd).comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have t₂ := (tendsto_rpow_atTop (sub_pos.mpr ha)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [eventually_gt_atTop 0, t₁.eventually (eventually_ge_atTop 2),
    t₂.eventually (eventually_ge_atTop (16*q))] with n hn h1 h2
  intro s hs
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  change 2 ≤ (n : ℝ)^d at h1
  change 16*q ≤ (n : ℝ)^(1+d-a) at h2
  have hlo : (n : ℝ)^d ≤ 2 * cap n d := by
    unfold cap
    linarith [Nat.lt_floor_add_one ((n : ℝ)^d)]
  rw [rpow_sub hn', rpow_add hn', rpow_one, le_div_iff₀ (by positivity)] at h2
  apply le_of_mul_le_mul_right _ (rpow_pos_of_pos hn' d)
  calc
    _ = (s:ℝ) * (n:ℝ)^d * q := by ring
    _ ≤ (s:ℝ) * (2 * cap n d) * q := by gcongr
    _ = 2 * ((s:ℝ) * cap n d) * q := by ring
    _ ≤ 2 * (8 * (n:ℝ)^a) * q := by gcongr
    _ ≤ _ := by linarith

theorem contraction {a d : ℝ} (ha : 1 < a) (had : a < 1+d) :
    ∀ᶠ n : ℕ in atTop, ∀ s : ℕ, (s : ℝ)*cap n d ≤ 8*(n:ℝ)^a →
      2*s < n ∧ (0 < s → 4*(n:ℝ)*((2*s:ℕ) : ℝ)^a ≤ (s:ℝ)*(n:ℝ)^a) := by
  have tq := tendsto_rpow_atTop (sub_pos.mpr ha)
  obtain ⟨q,hq,hq'⟩ := ((eventually_gt_atTop (2:ℝ)).and
    (tq.eventually (eventually_ge_atTop (4 * (2:ℝ)^a)))).exists
  have hq0 : 0 < q := by linarith
  filter_upwards [eventually_gt_atTop 0,floor_estimate (by linarith) had hq0]
    with n hn hh
  intro s hs
  have hsn := hh s hs
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  constructor
  · by_cases hs0 : s = 0
    · simpa [hs0] using hn
    have hs' : (0:ℝ) < s := by exact_mod_cast Nat.pos_of_ne_zero hs0
    have : 2*(s:ℝ) < n := by nlinarith
    exact_mod_cast this
  intro hs0
  have hs' : (0:ℝ) < s := by exact_mod_cast hs0
  have hpow : 4 * (2:ℝ)^a * (s:ℝ)^(a-1) ≤ (n:ℝ)^(a-1) := by
    calc
      _ ≤ q^(a-1) * (s:ℝ)^(a-1) := by gcongr
      _ = ((s:ℝ)*q)^(a-1) := by rw [Real.mul_rpow hs'.le hq0.le,mul_comm]
      _ ≤ _ := Real.rpow_le_rpow (by positivity) hsn (by linarith)
  rw [rpow_sub hs',rpow_one,rpow_sub hn',rpow_one] at hpow
  field_simp at hpow
  rw [Nat.cast_mul,Nat.cast_ofNat,Real.mul_rpow (by norm_num) hs'.le]
  linarith

/-- The recursion is stated per host, while the induction is on the extremal function. -/
theorem absorb {n s : ℕ} {a E e C : ℝ} (hC : 16 ≤ C)
    (hs : 0 < s → 4*(n:ℝ)*((2*s:ℕ) : ℝ)^a ≤ (s:ℝ)*(n:ℝ)^a)
    (hcut : E ≤ 2*(4*(n:ℝ)^a + e)) (hz : s = 0 → e = 0)
    (hmiss : (s:ℝ)*e ≤ (n:ℝ)*(C*((2*s:ℕ) : ℝ)^a)) :
    E ≤ C*(n:ℝ)^a := by
  have hc : 0 ≤ C := by linarith
  have he : 4*e ≤ C*(n:ℝ)^a := by
    by_cases h : s = 0
    · rw [hz h,mul_zero]
      positivity
    have h' := Nat.pos_of_ne_zero h
    apply le_of_mul_le_mul_left _ (by exact_mod_cast h' : (0:ℝ)<s)
    linarith [mul_le_mul_of_nonneg_left (hs h') hc]
  linarith [mul_le_mul_of_nonneg_right hC (Real.rpow_nonneg (Nat.cast_nonneg n) a)]

end Turaudit.Cap
