module

public import Audit.Arithmetic
public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Finset.Sigma

/-! Finite inequalities underneath the exponent computations of §§11, 13 and 14.
All pairs in offDiag are ordered. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Count
open Finset

variable {ι I C : Type*}

theorem cubic (a : ℕ) : a^3 ≤ 5*(a.descFactorial 3 + a) := by
  match a with
  | 0 | 1 | 2 => decide
  | n+3 =>
    simp only [Nat.descFactorial_succ,Nat.descFactorial_zero,Nat.sub_zero,mul_one]
    rw [show n+3-2=n+1 by omega,show n+3-1=n+2 by omega]
    ring_nf
    omega

theorem moment23 (s : Finset ι) (x : ι → ℝ) (hx : ∀ i ∈ s, 0 ≤ x i) :
    (∑ i ∈ s, x i^2)^2 ≤ (∑ i ∈ s, x i)*(∑ i ∈ s, x i^3) := by
  exact sum_sq_le_sum_mul_sum_of_sq_le_mul s hx (fun i hi => pow_nonneg (hx i hi) 3)
    (fun i _ => le_of_eq (by ring))

theorem moment13 (s : Finset ι) (x : ι → ℝ) (hx : ∀ i ∈ s, 0 ≤ x i) :
    (∑ i ∈ s, x i)^3 ≤ (s.card:ℝ)^2*(∑ i ∈ s, x i^3) :=
  pow_sum_le_card_mul_sum_pow hx 2

theorem cost_blocked (s : Finset ι) (x : ι → ℕ) {D T : ℕ}
    (h₁ : (∑ i ∈ s, x i) ≤ D) (h₃ : (∑ i ∈ s, (x i).descFactorial 3) ≤ T) :
    (∑ i ∈ s, x i^2)^2 ≤ 5*D*(T+D) := by
  have h := sum_sq_le_sum_mul_sum_of_sq_le_mul s
    (f := x) (g := fun i => x i^3) (r := fun i => x i^2)
    (fun _ _ => Nat.zero_le _) (fun _ _ => Nat.zero_le _)
    (fun i _ => le_of_eq (by ring))
  apply h.trans
  have hc : (∑ i ∈ s, x i ^ 3) ≤ 5*(T+D) := by
    apply (sum_le_sum (fun i (_ : i ∈ s) => cubic (x i))).trans
    rw [← mul_sum,sum_add_distrib]
    exact Nat.mul_le_mul_left _ (Nat.add_le_add h₃ h₁)
  exact (Nat.mul_le_mul h₁ hc).trans (le_of_eq (by ring))

theorem offdiag_identity (B : Finset I) : B.offDiag.card + B.card = B.card^2 := by
  rw [offDiag_card,sq]
  apply Nat.sub_add_cancel
  exact Nat.le_mul_self _

/-- T4 counts two DISTINCT choices from a finite fibre. -/
theorem cycles (s : Finset ι) (B : ι → Finset I) :
    (∑ i ∈ s, (B i).offDiag.card)^2 ≤
      (∑ i ∈ s, (B i).card)*(∑ i ∈ s, (B i).card^3) := by
  apply le_trans _ (sum_sq_le_sum_mul_sum_of_sq_le_mul s
    (r := fun i => (B i).card^2) (fun _ _ => Nat.zero_le _)
    (fun _ _ => Nat.zero_le _) (fun i _ => le_of_eq (by ring)))
  exact Nat.pow_le_pow_left (sum_le_sum fun i _ => by
    have h := offdiag_identity (B i); omega) _

/-- An exact off-diagonal lower estimate for the eligible triples of §14.3.
B c is the fibre of witnesses accepting c. -/
theorem eligible (Q : Finset C) (B : C → Finset I) :
    (∑ c ∈ Q, (B c).card)^2 ≤ Q.card *
      ((Q.sigma fun c => (B c).offDiag).card + ∑ c ∈ Q, (B c).card) := by
  rw [card_sigma,← sum_add_distrib]
  simp_rw [offdiag_identity]
  exact sq_sum_le_card_mul_sum_sq

theorem exchange (Q : Finset C) (W : Finset I) (R : I → C → Prop) [∀ i c, Decidable (R i c)] :
    (∑ c ∈ Q, (W.filter fun i => R i c).card) =
      ∑ i ∈ W, (Q.filter fun c => R i c).card := by
  simp_rw [card_filter]
  rw [sum_comm]

/-- The two path cutoffs of §13. -/
theorem tail_cycles (s : Finset ι) (B : ι → Finset I) (A : ℕ) :
    A * (∑ i ∈ s with A < (B i).card, (B i).card) ≤
      ∑ i ∈ s, (B i).offDiag.card := by
  rw [mul_sum]
  apply le_trans _ (sum_le_sum_of_subset (filter_subset (fun i => A < (B i).card) s))
  apply sum_le_sum
  intro i hi
  have hh := (mem_filter.mp hi).2
  have he := offdiag_identity (B i)
  have hm := Nat.mul_le_mul_right (B i).card (show A+1 ≤ (B i).card from hh)
  rw [add_mul,one_mul,← sq] at hm
  omega

end Turaudit.Count
