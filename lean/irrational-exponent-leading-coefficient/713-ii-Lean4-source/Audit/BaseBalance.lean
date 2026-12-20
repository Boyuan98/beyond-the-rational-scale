module

public import Audit.BaseBatch

/-! A single weighted average fixes a frame with many steps and a low witness-to-step ratio. No dyadic pigeonhole or power slack is needed here. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Subcritical
open Finset SimpleGraph Rect Cubic CycleGroup Turaudit.Small Filter PowScale
open scoped Classical
theorem balance {α : Type*} {U : Finset α} {f g : α → ℕ} {M C : ℕ}
    (hm : 0<M) (he : M = ∑ u ∈ U, f u) (hg : ∑ u ∈ U, g u ≤ C) :
    ∃ u ∈ U, M ≤ 2*U.card*f u ∧ M*g u ≤ 2*(C+1)*f u := by
  have hn : U.Nonempty := by
    by_contra hu
    rw [not_nonempty_iff_eq_empty.mp hu,sum_empty] at he
    omega
  by_contra! ht
  have hl (u : α) (hu : u ∈ U) :
      2*U.card*(C+1)*f u < M*(C+1)+U.card*M*g u := by
    rcases lt_or_ge (2*U.card*f u) M with h|h
    · have hx := Nat.mul_lt_mul_of_pos_right h (Nat.succ_pos C)
      exact (show _ < M*(C+1) by linarith only [hx]).trans_le (Nat.le_add_right _ _)
    · have hx := Nat.mul_lt_mul_of_pos_left (ht u hu h) (card_pos.mpr hn)
      exact (show _ < U.card*M*g u by linarith only [hx]).trans_le (Nat.le_add_left _ _)
  have hu := sum_lt_sum_of_nonempty hn hl
  rw [sum_add_distrib,sum_const,smul_eq_mul,← mul_sum,← mul_sum,← he] at hu
  linarith only [hu,Nat.mul_le_mul_left (U.card*M) (hg.trans (Nat.le_succ C))]

end Turaudit.Subcritical
