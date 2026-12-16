module

public import Audit.RateCompare

/-! Extract a fixed root of a one-sided bound without assuming convergence of logarithms or eventual positivity of the counts. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.PowScale
open Filter Real Topology
open scoped Classical
variable {b : Base} {u v w : ℕ → ℕ} {a c d : ℝ} {j : ℕ}

theorem UpperRate.root (h : UpperRate b (fun i => u i^j) a) (hj : 0<j)
    (ha : a ≤ c*j) : UpperRate b u c := by
  refine ⟨nat_bound fun ε he => ?_⟩
  have hs : a < (c+ε)*(j:ℝ) := by
    rw [add_mul]
    exact ha.trans_lt (lt_add_of_pos_right _ (mul_pos he (Nat.cast_pos.mpr hj)))
  filter_upwards [b.pos,h.est.strict hs] with i hi hh
  rw [Nat.cast_pow,rpow_mul_natCast hi.le] at hh
  by_contra! hbad
  exact (not_lt_of_ge hh) (pow_lt_pow_left₀ hbad (rpow_nonneg hi.le _) hj.ne')

theorem LowerRate.root (h : LowerRate b (fun i => u i^j) a) (hj : 0<j)
    (ha : c*j ≤ a) : LowerRate b u c := by
  refine ⟨fun ε he => ?_⟩
  have hs : (c-ε)*(j:ℝ) < a := by
    rw [sub_mul]
    exact (sub_lt_self _ (mul_pos he (Nat.cast_pos.mpr hj))).trans_le ha
  filter_upwards [b.pos,h.est _ (sub_pos.mpr hs)] with i hi hh
  rw [sub_sub_cancel,Nat.cast_pow,rpow_mul_natCast hi.le] at hh
  by_contra! hbad
  exact (not_lt_of_ge hh) (pow_lt_pow_left₀ hbad (Nat.cast_nonneg _) hj.ne')

end Turaudit.PowScale
