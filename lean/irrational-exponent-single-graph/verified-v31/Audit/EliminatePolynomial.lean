module

public import Audit.EliminatePadded
public import Audit.EliminateDigits
public import Mathlib.Algebra.Polynomial.Degree.Lemmas

/-! The scalar determinant polynomial of a padded array. Its degree and every coefficient are independent of the required consistency budget. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Eliminate
open Finset Matrix
open scoped Classical
open Polynomial
variable {K : Type} [Field K] {v : ℕ} {r : ℕ}

def polynomial (A : Rows v r K) : K[X] :=
  ∑ t : Pick v r, monomial (encode t) (atChoice A t).det

theorem coefficient (A : Rows v r K) (u : Pick v r) :
    (polynomial A).coeff (encode u)=(atChoice A u).det := by
  simp [polynomial,coeff_monomial,Finsupp.single_apply,injective.eq_iff]

theorem degree (A : Rows v r K) :
    (polynomial A).natDegree ≤ (r+1)^v := by
  apply natDegree_sum_le_of_forall_le
  exact fun u _ => (natDegree_monomial_le _).trans (small u).le

def powers (x : K) : Weights v r K := fun i a => (x^power r i)^a.val

theorem evaluated (A : Rows v r K) (x : K) :
    (polynomial A).eval x=(atWeights A (powers x)).det := by
  rw [polynomial,eval_finsetSum,expand]
  refine sum_congr rfl fun t _ => ?_
  rw [eval_monomial,mul_comm,encode]
  simp only [powers,←pow_mul,Finset.prod_pow_eq_pow_sum]

variable [NeZero r]

theorem eliminate (hv : 0<v) (A : Rows v r K) (B : Row v K) (x : K)
    (ha : ∀ i, atWeights A (powers x) i ⬝ᵥ B=0)
    (he : ∀ i, ∃ a, A i a ⬝ᵥ B≠0) :
    ∃ t : Tag v, polynomial (augmented t A)≠0 ∧
      (polynomial (augmented t A)).eval x=0 := by
  obtain ⟨t,ht,u,hu⟩ := find hv A (powers x) (fun _ => by simp [powers]) B ha he
  refine ⟨t,?_,by rw [evaluated];exact ht⟩
  intro h
  exact hu (by rw [←coefficient,h,coeff_zero])

end Turaudit.Eliminate
