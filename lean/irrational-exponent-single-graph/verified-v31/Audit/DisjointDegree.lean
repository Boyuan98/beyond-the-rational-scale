module

public import Audit.Subfield
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-! The polynomial step for the singular case of §5.1.
After replacing the last row by an individual coefficient vector,
a zero determinant stays zero. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Select
open Polynomial Finset Matrix
open scoped Classical

theorem spaced (D j : ℕ) :
    D * (∑ i ∈ range j, (D+2)^i) < (D+2)^j := by
  induction j with
  | zero => simp
  | succ i hi =>
    rw [sum_range_succ,mul_add,pow_succ]
    rw [mul_add ((D+2)^i) D 2,mul_comm ((D+2)^i) D]
    omega

variable {R : Type*} [CommRing R]

theorem disjoint_coefficients {h : ℕ} (I : Finset ℕ) (P : ℕ → R[X])
    (hh : ∀ i ∈ I, (P i).natDegree < h)
    (hz : ∑ i ∈ I, P i * X^(h*i) = 0) : ∀ i ∈ I, P i = 0 := by
  intro i hi
  ext n
  rw [coeff_zero]
  by_cases hn : n < h
  · have he := congrArg (fun p : R[X] => p.coeff (n+h*i)) hz
    change (∑ i ∈ I, P i * X^(h*i)).coeff (n+h*i) = 0 at he
    rw [finsetSum_coeff,sum_eq_single_of_mem i hi,coeff_mul_X_pow] at he
    · exact he
    intro j hj hji
    rw [coeff_mul_X_pow']
    rcases lt_or_gt_of_ne hji with hl|hg
    · have hc := Nat.mul_le_mul_left h (show j+1 ≤ i from hl)
      rw [Nat.mul_add,Nat.mul_one] at hc
      split
      · exact coeff_eq_zero_of_natDegree_lt ((hh j hj).trans_le (by omega))
      · rfl
    · have hc := Nat.mul_le_mul_left h (show i+1 ≤ j from hg)
      rw [Nat.mul_add,Nat.mul_one] at hc
      rw [ite_eq_right (by omega)]
  exact coeff_eq_zero_of_natDegree_lt ((hh i hi).trans_le (by omega))

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem expand_row (M : Matrix ι ι R) (j : ι)
    (I : Finset ℕ) (W : ℕ → ι → R) (a : ℕ → R) :
    (M.updateRow j (∑ i ∈ I, a i • W i)).det =
      ∑ i ∈ I, (M.updateRow j (W i)).det * a i := by
  induction I using Finset.induction_on with
  | empty =>
    simp only [sum_empty]
    simpa using det_updateRow_smul M j 0 (0 : ι → R)
  | @insert x s hx ih =>
    rw [sum_insert hx,sum_insert hx,det_updateRow_add,det_updateRow_smul,ih,mul_comm (a x)]

theorem replace_row {h : ℕ} (M : Matrix ι ι R[X]) (j : ι)
    (I : Finset ℕ) (W : ℕ → ι → R[X])
    (hh : ∀ i ∈ I, (M.updateRow j (W i)).det.natDegree < h)
    (hz : (M.updateRow j (∑ i ∈ I, (X^(h*i) : R[X]) • W i)).det = 0) :
    ∀ i ∈ I, (M.updateRow j (W i)).det = 0 := by
  rw [expand_row] at hz
  exact disjoint_coefficients I _ hh hz

end Turaudit.Select
