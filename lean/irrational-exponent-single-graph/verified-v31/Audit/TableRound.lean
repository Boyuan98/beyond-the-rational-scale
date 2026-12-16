module

public import Audit.TableWindow

/-! Choose integer table units by rounding up, and round the load threshold down. Their powers are compared with the original real scale. -/
@[expose] public section
set_option autoImplicit false
set_option exponentiation.threshold 50000
noncomputable section
namespace Turaudit.Boards
open SimpleGraph Finset Filter Real
open scoped Classical
variable {N e b h : ℝ} {k n q : ℕ} {s : UnitScale}

structure Ranges (N e b : ℝ) (s : UnitScale) (q : ℕ) : Prop extends Window N e b where
  umin : N^(1-1004*e) ≤ s.u
  umax : (s.u:ℝ) ≤ N^(1-1003*e)
  tmin : N^e ≤ s.t
  tmax : (s.t:ℝ) ≤ N^(e+e/10000)
  qmin : N^(1-b/2-e) ≤ q
  qmax : (q:ℝ) ≤ N^(1-b/2)

theorem Window.ranges (w : Window N e b) : ∃ s q, Ranges N e b s q := by
  let u := ⌈N^(1-1004*e)⌉₊
  let t := ⌈N^e⌉₊
  let q := ⌊N^(1-b/2)⌋₊
  have he := w.ep
  have hu : N^(1-1004*e) ≤ (u:ℝ) := Nat.le_ceil _
  have ht : N^e ≤ (t:ℝ) := Nat.le_ceil _
  have ht' : (t:ℝ) ≤ N^(e+e/10000) := w.ceil_upper he.le
  have hh : (t:ℝ)^10000 ≤ (u:ℝ) :=
    (LossPower.raise w.one (Nat.cast_nonneg _) ht' 10000
      (z:=1-1004*e) (by push_cast; linarith [w.minor])).trans hu
  have hi : (256:ℝ) ≤ t := (le_trans (by norm_num : (256:ℝ) ≤ 2080) w.large).trans ht
  let s : UnitScale := ⟨u,t,by exact_mod_cast hh,by exact_mod_cast hi⟩
  refine ⟨s,q,w,hu,?_,ht,ht',w.floor_lower (by linarith [w.small,w.minor]),
    Nat.floor_le (rpow_nonneg w.positive.le _)⟩
  exact (w.ceil_upper (show 0≤1-1004*e by linarith [w.minor])).trans
    (rpow_le_rpow_of_exponent_le w.one.le (by linarith))

theorem Ranges.upper (w : Ranges N e b s q) (i j : ℕ) {r : ℝ}
    (h : (1-1003*e)*i + (e+e/10000)*j ≤ r) : (s.M i j:ℝ) ≤ N^r := by
  unfold UnitScale.M
  push_cast
  apply LossPower.prod w.one (by positivity)
    (LossPower.raise w.one (Nat.cast_nonneg _) w.umax i le_rfl)
    (LossPower.raise w.one (Nat.cast_nonneg _) w.tmax j le_rfl) h

theorem Ranges.lower (w : Ranges N e b s q) (i j : ℕ) {r : ℝ}
    (h : r ≤ (1-1004*e)*i + e*j) : N^r ≤ (s.M i j:ℝ) := by
  apply (rpow_le_rpow_of_exponent_le w.one.le h).trans
  rw [rpow_add w.positive,rpow_mul_natCast w.positive.le,rpow_mul_natCast w.positive.le]
  unfold UnitScale.M
  push_cast
  have hn := w.positive
  exact mul_le_mul (pow_le_pow_left₀ (by positivity) w.umin _)
    (pow_le_pow_left₀ (by positivity) w.tmin _) (by positivity) (by positivity)

end Turaudit.Boards
