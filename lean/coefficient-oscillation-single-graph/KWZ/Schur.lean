import KWZ.Moments

/-! # A weighted Schur estimate and label collision bounds -/

namespace KWZ.Walk
open Matrix Finset
variable {V L : Type*} [Fintype V] [Fintype L] [DecidableEq V]
  {M A : Matrix V V ℝ} {h : V → ℝ} {c : ℝ}

lemma split_two {x y a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    2 * x * y ≤ x^2 / a * b + y^2 / b * a := by
  field_simp
  nlinarith only [sq_nonneg (b*x-a*y)]

omit [DecidableEq V] in
lemma schur (hs : Aᵀ = A) (ha : ∀ i j, 0 ≤ A i j)
    (hp : ∀ i, 0 < h i) (hb : ∀ i, (A *ᵥ h) i ≤ c * h i) (x : V → ℝ) :
    (∑ i, ∑ j, x i * A i j * x j) ≤ c * ∑ i, x i ^ 2 := by
  let F := fun i j => x i ^ 2 / h i * (A i j * h j)
  have hu (i : V) : (∑ j, F i j) ≤ c * x i ^ 2 := by
    unfold F
    rw [← mul_sum]
    calc
      _ ≤ x i ^ 2 / h i * (c * h i) :=
        mul_le_mul_of_nonneg_left (hb i) (div_nonneg (sq_nonneg _) (hp i).le)
      _ = _ := by have := hp i; field_simp
  have hv (i j : V) : 2 * (x i * A i j * x j) ≤ F i j + F j i := by
    have ht : A j i = A i j := congrFun (congrFun hs i) j
    unfold F
    rw [ht]
    nlinarith only [mul_le_mul_of_nonneg_left (split_two (x := x i) (y := x j) (hp i) (hp j))
      (ha i j)]
  have hw := sum_le_sum (s := univ) (fun i _ => sum_le_sum (s := univ) (fun j _ => hv i j))
  simp only [sum_add_distrib, ← mul_sum] at hw
  rw [sum_comm (f := fun i j => F j i)] at hw
  have hx := sum_le_sum (s := univ) (fun i _ => hu i)
  rw [← mul_sum] at hx
  linarith only [hw,hx]

theorem schur_trace (hM : Mᵀ = M) (hs : Aᵀ = A) (ha : ∀ i j, 0 ≤ A i j)
    (hp : ∀ i, 0 < h i) (hb : ∀ i, (A *ᵥ h) i ≤ c * h i) (r : ℕ) :
    trace (A * M^(2*r)) ≤ c * trace (M^(2*r)) := by
  rw [even_trace hM,two_mul,pow_add,← Matrix.mul_assoc,trace_mul_cycle,mul_sum]
  have ht : (M^r)ᵀ = M^r := by rw [transpose_pow,hM]
  apply sum_le_sum
  intro i _
  rw [diag_apply,mul_apply]
  simp only [mul_apply,sum_mul]
  rw [sum_comm]
  simp_rw [show ∀ j, (M^r) j i = (M^r) i j from fun j => congrFun (congrFun ht i) j]
  exact schur hs ha hp hb ((M^r) i)

end KWZ.Walk
