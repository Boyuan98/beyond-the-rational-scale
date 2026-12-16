module

public import Audit.TraceReflect

/-! Weighted Schur estimate tested directly against finite columns.
No operator norms or spectral theorem enter the proof. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Reflect
open Finset Matrix

theorem scalar (a b u v : ℝ) (hu : 0 < u) (hv : 0 < v) :
    2*(a*b) ≤ a^2/u*v + b^2/v*u := by
  field_simp
  nlinarith [sq_nonneg (a*v-b*u)]

variable {V : Type*} [Fintype V] {M : Mat V} {u : V → ℝ} {c : ℝ}

def Nonneg (A : Mat V) := ∀ i j, 0 ≤ A i j

theorem quadratic (hm : Nonneg M) (hs : Mᵀ=M) (hu : ∀ i, 0 < u i)
    (h : ∀ i, (M *ᵥ u) i ≤ c*u i) (x : V → ℝ) :
    (∑ i, x i*(M *ᵥ x) i) ≤ c*(∑ i, x i^2) := by
  let f := fun i j => (x i^2/u i)*(M i j*u j)
  have hr : ∀ i, ∑ j, f i j ≤ c*x i^2 := by
    intro i
    dsimp only [f]
    rw [← Finset.mul_sum]
    apply le_trans (mul_le_mul_of_nonneg_left (h i)
      (div_nonneg (sq_nonneg (x i)) (hu i).le))
    exact le_of_eq (by have := hu i; field_simp)
  have hp : ∀ i j, 2*(x i*(M i j*x j)) ≤ f i j+f j i := by
    intro i j
    have ht : M j i=M i j := congrFun (congrFun hs i) j
    dsimp only [f]
    rw [ht]
    have hh := mul_le_mul_of_nonneg_left (scalar (x i) (x j) (u i) (u j)
      (hu i) (hu j)) (hm i j)
    linarith
  have hh := sum_le_sum (s:=univ) (fun i _ =>
    sum_le_sum (s:=univ) (fun j _ => hp i j))
  simp only [sum_add_distrib,← Finset.mul_sum] at hh
  rw [show (∑ i, ∑ j, f j i) = ∑ i, ∑ j, f i j from Finset.sum_comm] at hh
  have ht := sum_le_sum (s:=univ) (fun i _ => hr i)
  rw [← Finset.mul_sum] at ht
  simp only [Matrix.mulVec,dotProduct]
  linarith

theorem cols (M A : Mat V) :
    trace (Aᵀ*(M*A)) = ∑ j, ∑ i, A i j * (M *ᵥ (fun k => A k j)) i := by
  rw [inner, Finset.sum_comm]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  rw [Matrix.mul_apply]
  rfl

theorem schur (hm : Nonneg M) (hs : Mᵀ=M) (hu : ∀ i, 0 < u i)
    (h : ∀ i, (M *ᵥ u) i ≤ c*u i) (A : Mat V) :
    trace (Aᵀ*(M*A)) ≤ c * trace (Aᵀ*A) := by
  rw [cols,inner,Finset.sum_comm (f:=fun i j => A i j * A i j),Finset.mul_sum]
  apply sum_le_sum
  intro j _
  simpa only [pow_two] using quadratic hm hs hu h (fun i => A i j)

theorem schur_power [DecidableEq V] (hm : Nonneg M) (hs : Mᵀ=M) (hu : ∀ i, 0 < u i)
    (h : ∀ i, (M *ᵥ u) i ≤ c*u i) {A : Mat V} (ha : Aᵀ=A) (n : ℕ) :
    trace (M*A^(2*n)) ≤ c*trace (A^(2*n)) := by
  have ht := schur hm hs hu h (A^n)
  rw [transpose_pow,ha,trace_mul_comm (A^n) (M*A^n),Matrix.mul_assoc,
    ← pow_add,← two_mul] at ht
  exact ht

end Turaudit.Reflect
