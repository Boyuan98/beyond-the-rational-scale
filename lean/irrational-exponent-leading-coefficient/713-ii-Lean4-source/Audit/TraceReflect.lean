module

public import Audit.FiniteMoments
public import Mathlib.LinearAlgebra.Matrix.Trace

/-! A spectral-theorem-free reflection argument for §7.3. Powers and
traces are those of finite real matrices. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Reflect
open Finset Matrix
variable {V : Type*} [Fintype V]

abbrev Mat (V : Type*) := Matrix V V ℝ

theorem inner (A B : Mat V) :
    trace (Aᵀ*B) = ∑ i, ∑ j, A i j * B i j := by
  simp only [trace,diag_apply]
  rw [Finset.sum_comm]
  apply sum_congr rfl
  intro i _
  rw [Matrix.mul_apply]
  simp only [Matrix.transpose_apply]

theorem frob (A B : Mat V) :
    trace (Aᵀ*B)^2 ≤ trace (Aᵀ*A)*trace (Bᵀ*B) := by
  rw [inner,inner,inner]
  have h := sum_mul_sq_le_sq_mul_sq (univ : Finset (V × V))
    (fun x => A x.1 x.2) (fun x => B x.1 x.2)
  simpa only [Fintype.sum_prod_type,pow_two] using h

theorem double (A B : Mat V) :
    2*trace (Aᵀ*B) ≤ trace (Aᵀ*A)+trace (Bᵀ*B) := by
  rw [inner,inner,inner,Finset.mul_sum,← sum_add_distrib]
  apply sum_le_sum
  intro i _
  rw [Finset.mul_sum,← sum_add_distrib]
  apply sum_le_sum
  intro j _
  nlinarith [sq_nonneg (A i j-B i j)]

variable [DecidableEq V] {A C : Mat V}

def pair (A C : Mat V) (i j : ℕ) := trace (C*A^i*C*A^j)

theorem swap (i j : ℕ) : pair A C i j = pair A C j i := by
  unfold pair
  rw [Matrix.mul_assoc (C*A^i) C, Matrix.mul_assoc (C*A^j) C,trace_mul_comm]

theorem cross (ha : Aᵀ=A) (hc : Cᵀ=C) (i j k l : ℕ) :
    trace ((A^i*C*A^j)ᵀ*(A^k*C*A^l)) = pair A C (i+k) (l+j) := by
  rw [transpose_mul,transpose_mul,transpose_pow,transpose_pow,ha,hc]
  unfold pair
  rw [pow_add,pow_add]
  simp only [Matrix.mul_assoc]
  rw [trace_mul_comm (A^j)]
  simp only [Matrix.mul_assoc]

theorem mid (ha : Aᵀ=A) (hc : Cᵀ=C) (i j k l : ℕ) :
    2*pair A C (i+k) (j+l) ≤ pair A C (i+i) (j+j) + pair A C (k+k) (l+l) := by
  have h := double (A^i*C*A^j) (A^k*C*A^l)
  rw [cross ha hc,cross ha hc,cross ha hc,Nat.add_comm l j] at h
  exact h

/-- On a finite interval a midpoint-convex sequence is bounded
above by its common endpoint value. -/
theorem end_max (f : ℕ → ℝ) (n : ℕ) (h : ∀ i, i+2 ≤ n →
    2*f (i+1) ≤ f i+f (i+2)) (he : f n = f 0) (i : ℕ) (hi : i ≤ n) : f i ≤ f 0 := by
  have rise : ∀ k j : ℕ, n=j+1+k → f j < f (j+1) → f (j+1) ≤ f n := by
    intro k
    induction k with
    | zero => intro j h₁ _; rw [h₁,Nat.add_zero]
    | succ k ih =>
      intro j h₁ h₂
      have h₃ : f (j+1) < f (j+2) := by linarith [h j (by omega)]
      exact h₃.le.trans (ih (j+1) (by omega) h₃)
  induction i with
  | zero => exact le_rfl
  | succ i ih =>
    by_contra! h'
    have hh := rise (n-(i+1)) i (by omega) ((ih (by omega)).trans_lt h')
    linarith

end Turaudit.Reflect
