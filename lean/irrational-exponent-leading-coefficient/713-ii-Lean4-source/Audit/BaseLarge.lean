module

public import Audit.BaseBatch

/-! An explicit integer threshold at the witnesses replaces a further dyadic classification. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Subcritical
open Finset SimpleGraph Rect Cubic CycleGroup Turaudit.Small Filter PowScale
open scoped Classical
variable {W : Type*} [Fintype W] {H : Reln W} {G : SimpleGraph W}
    {x y w A : W} {a j K n R q L p : ℕ} {hn : R0.Legal n}

def bar (H : Reln W) (j : ℕ) := weight H j/(2*Fintype.card W+1)
def hosts (H : Reln W) (j : ℕ) := tall H j (bar H j)

theorem bar_bound (H : Reln W) (j : ℕ) :
    weight H j ≤ (2*Fintype.card W+1)*(bar H j+1) := by
  rw [mul_comm]
  exact ((Nat.div_lt_iff_lt_mul (by positivity : 0<2*Fintype.card W+1)).mp
    (Nat.lt_succ_self (bar H j))).le

theorem Data.spread (h : Data G H j R) (q : ℕ) :
    weight H j ≤ Fintype.card W*q+(tall H j q).card*R^2 := by
  have he : weight H j ≤ ∑ w, (q + if q ≤ (menu H j w).card then R^2 else 0) := by
    rw [total]
    apply sum_le_sum
    intro w _
    split
    · exact (h.size w).trans (Nat.le_add_left _ _)
    · omega
  rw [sum_add_distrib,← sum_filter,sum_const,sum_const,card_univ,smul_eq_mul,smul_eq_mul] at he
  exact he

theorem Data.hosts (h : Data G H j R) :
    weight H j ≤ 2*R^2*(Subcritical.hosts H j).card := by
  have hh : (2*Fintype.card W+1)*bar H j ≤ weight H j := Nat.mul_div_le _ _
  unfold Subcritical.hosts
  linarith only [h.spread (bar H j),hh,Nat.zero_le (bar H j)]

end Turaudit.Subcritical
