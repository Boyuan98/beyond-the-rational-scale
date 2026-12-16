module

public import Audit.FourDouble

/-! Find a neighbourhood with enough vertices and few bad pairs, by comparing its quadratic mass to the total number of bad pairs. -/
@[expose] public section
set_option autoImplicit false
set_option exponentiation.threshold 50000
noncomputable section
namespace Turaudit.Boards
open SimpleGraph Finset Pairing Low FinCount
open scoped Classical
variable {W : Type*} {U : Latin W} {V X Y : Finset W} {x y z a b : W} {d D r t : ℕ}

theorem four_cost {n : ℕ} (hp : 0<n*d) (hr : 4*D*r≤n*d) (ht : 64*D*t≤d^2) :
    D*(D*r^2+32*(n^2*t)) < (n*d)^2 := by
  have ha := Nat.pow_le_pow_left hr 2
  have hb := Nat.mul_le_mul_left (n^2) ht
  have hc : 0<(n*d)^2 := pow_pos hp _
  nlinarith only [ha,hb,hc]

theorem Latin.sample (hu : U.left.card ≤ D) (h : ∀ x ∈ X, d ≤ (U.support x).card)
    (hp : 0<X.card*d) (hr : 4*D*r ≤ X.card*d) (ht : 64*D*t ≤ d^2) :
    ∃ I ⊆ X, r ≤ I.card ∧ 32*(U.poor I t).card ≤ I.card^2 := by
  by_contra! hh
  have he (a : W) : (U.neigh X a).card^2 ≤
      r^2 + 32*(U.poor (U.neigh X a) t).card := by
    by_cases ha : r ≤ (U.neigh X a).card
    · have hl := hh (U.neigh X a) (filter_subset _ _) ha
      omega
    have ht := Nat.pow_le_pow_left (not_le.mp ha).le 2
    omega
  have hs := sum_le_sum (s:=U.left) (fun a _ => he a)
  rw [sum_add_distrib,sum_const,smul_eq_mul,← mul_sum] at hs
  refine (four_cost hp hr ht).not_ge ((Latin.square h).trans ?_)
  exact Nat.mul_le_mul hu (hs.trans (Nat.add_le_add (Nat.mul_le_mul_right _ hu)
    (Nat.mul_le_mul_left _ (U.bad_sum X t))))

end Turaudit.Boards
