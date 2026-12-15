import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Data.Real.Sqrt
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Weighted trace bounds without diagonalization
The two interpolations use a single finite maximum argument. The adjacent
even moments follow by discrete convexity of the moments after scaling.
-/

namespace KWZ.Walk
open Matrix Finset

variable {V : Type*} [Fintype V] [DecidableEq V]
  {M B C : Matrix V V ℝ}

omit [DecidableEq V] in
lemma frob (X Y : Matrix V V ℝ) :
    2 * trace (Xᵀ * Y) ≤ trace (Xᵀ * X) + trace (Yᵀ * Y) := by
  simp only [trace, diag_apply, mul_apply, transpose_apply, mul_sum, ← sum_add_distrib]
  exact sum_le_sum fun i _ => sum_le_sum fun j _ => by
    nlinarith only [sq_nonneg (X j i - Y j i)]

lemma inner (hM : Mᵀ = M) (hB : Bᵀ = B) (C : Matrix V V ℝ) (a b c d : ℕ) :
    trace ((M^a * B * M^b)ᵀ * (M^c * C * M^d)) =
      trace (B * M^(a+c) * C * M^(b+d)) := by
  rw [transpose_mul, transpose_mul, transpose_pow, transpose_pow, hM, hB,
    Matrix.mul_assoc, trace_mul_comm (M^b), pow_add, Nat.add_comm b, pow_add]
  simp only [Matrix.mul_assoc]

lemma cross (hM : Mᵀ = M) (hB : Bᵀ = B) (hC : Cᵀ = C) (a b c d : ℕ) :
    2 * trace (B * M^(a+c) * C * M^(b+d)) ≤
      trace (B * M^(a+a) * B * M^(b+b)) + trace (C * M^(c+c) * C * M^(d+d)) := by
  rw [← inner hM hB C, ← inner hM hB B, ← inner hM hC C]
  exact frob _ _

lemma fold_trace {r l j : ℕ} (hjl : 2*l ≤ j) (hju : j+2*l ≤ 2*r) :
    ∃ i ∈ Icc (2*l) r, trace (B*M^j*B*M^(2*r-j)) = trace (B*M^i*B*M^(2*r-i)) := by
  by_cases hj : j ≤ r
  · exact ⟨j,mem_Icc.mpr ⟨hjl,hj⟩,rfl⟩
  · refine ⟨2*r-j,mem_Icc.mpr (by omega),?_⟩
    rw [show 2*r-(2*r-j) = j by omega,
      Matrix.mul_assoc (B*M^j), trace_mul_comm, ← Matrix.mul_assoc]

/-- Equations (5) and (6), with l = 0 and l = 1 respectively. -/
theorem interpolate (hM : Mᵀ = M) (hB : Bᵀ = B) {r l j : ℕ}
    (hjl : 2*l ≤ j) (hju : j+2*l ≤ 2*r) :
    trace (B*M^j*B*M^(2*r-j)) ≤ trace (B*M^(2*l)*B*M^(2*r-2*l)) := by
  let F := fun i : ℕ => trace (B*M^i*B*M^(2*r-i))
  have hm : (Icc (2*l) r).Nonempty := ⟨2*l,mem_Icc.mpr (by omega)⟩
  obtain ⟨i,hi,hmax⟩ := exists_max_image _ F hm
  have hmax' (k : ℕ) (hkl : 2*l ≤ k) (hku : k+2*l ≤ 2*r) : F k ≤ F i := by
    obtain ⟨k',hk',he⟩ := fold_trace (M := M) (B := B) hkl hku
    exact le_trans (le_of_eq he) (hmax _ hk')
  apply (hmax' _ hjl hju).trans
  rw [mem_Icc] at hi
  have h := cross hM hB hB l (r-l) (i-l) (r-(i-l))
  rw [show l+(i-l)=i by omega, show r-l+(r-(i-l))=2*r-i by omega,
    show l+l=2*l by omega, show r-l+(r-l)=2*r-2*l by omega,
    show r-(i-l)+(r-(i-l))=2*r-(i-l+(i-l)) by omega] at h
  have ht := hmax' (i-l+(i-l)) (by omega) (by omega)
  unfold F at ht ⊢
  linarith only [h,ht]

theorem edge_interpolate (hM : Mᵀ = M) (hB : Bᵀ = B) {r j : ℕ} (hj : j ≤ 2*r) :
    trace (B*M^j*B*M^(2*r-j)) ≤ trace (B^2*M^(2*r)) := by
  simpa only [mul_zero, pow_zero, mul_one, Nat.sub_zero, sq] using
    interpolate (r := r) (j := j) (l := 0) hM hB (by omega) (by omega)

theorem vertex_interpolate (hM : Mᵀ = M) (hB : Bᵀ = B) {r j : ℕ}
    (hl : 2 ≤ j) (hu : j+2 ≤ 2*r) :
    trace (B*M^j*B*M^(2*r-j)) ≤ trace (B*M^2*B*M^(2*r-2)) :=
  interpolate (l := 1) hM hB hl hu

/-- Mixed pairs of a vertex mark B and a nonincident edge mark C. -/
theorem mixed_interpolate (hM : Mᵀ = M) (hB : Bᵀ = B) (hC : Cᵀ = C)
    {r j k : ℕ} (hj : 0 < j) (hk : 0 < k) (he : j+k = 2*r+1) :
    2*trace (B*M^j*C*M^k) ≤
      trace (B*M^2*B*M^(2*r)) + trace (C^2*M^(2*r)) := by
  have aux (u v : ℕ) (hu : 0 < u) (hv : 0 < v) (huv : u+v = 2*r+1)
      (hue : u % 2 = 0) :
      2*trace (B*M^u*C*M^v) ≤
        trace (B*M^2*B*M^(2*r)) + trace (C^2*M^(2*r)) := by
    let a := u / 2
    let b := r - a
    have h := cross hM hB hC a (b+1) a b
    unfold b a at h
    rw [show u/2+u/2 = u by omega, show r-u/2+1+(r-u/2) = v by omega,
      show r-u/2+1+(r-u/2+1) = 2*(r+1)-u by omega,
      show r-u/2+(r-u/2) = 2*r-u by omega] at h
    have h₁ := vertex_interpolate (r := r+1) (j := u) hM hB (by omega) (by omega)
    rw [show 2*(r+1)-2 = 2*r by omega] at h₁
    exact h.trans (add_le_add h₁ (edge_interpolate hM hC (by omega)))
  by_cases h : j % 2 = 0
  · exact aux j k hj hk he h
  · rw [← trace_transpose,transpose_mul,transpose_mul,transpose_mul,transpose_pow,
      transpose_pow,hM,hC,hB,← Matrix.mul_assoc,← Matrix.mul_assoc,
      trace_mul_comm _ B,← Matrix.mul_assoc,← Matrix.mul_assoc]
    exact aux k j hk hj (by omega) (by omega)

end KWZ.Walk
