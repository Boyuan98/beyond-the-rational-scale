module

public import Audit.TraceReflect

/-! An integer-power version of the trace ratio criterion for a closed walk.
It needs no interpolation theorem for eigenvalues. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Reflect
open Finset Matrix

/-- If the last ratio is small, all preceding ratios are at most that
large. The proof also covers zero terms. -/
theorem backward (t : ℕ → ℝ) (ht : ∀ n, 0 ≤ t n)
    (hf : ∀ n, t (n+1)^2 ≤ t n*t (n+2)) (c : ℝ) (hc : 0 ≤ c) (n : ℕ)
    (hh : t (n+1) ≤ c*t n) : t (n+1) ≤ c^(n+1)*t 0 := by
  induction n with
  | zero => simpa using hh
  | succ n ih =>
    have h : t (n+1) ≤ c*t n := by
      rcases (ht (n+1)).eq_or_lt with h|h
      · rw [← h]; exact mul_nonneg hc (ht n)
      apply le_of_mul_le_mul_right _ h
      rw [← pow_two]
      apply (hf n).trans
      apply le_trans (mul_le_mul_of_nonneg_left hh (ht n))
      exact le_of_eq (by ring)
    apply hh.trans
    apply le_trans (mul_le_mul_of_nonneg_left (ih h) hc)
    rw [pow_succ' c (n+1),_root_.mul_assoc]

variable {V : Type*} [Fintype V] [DecidableEq V] {A : Mat V}

def moments (A : Mat V) (n : ℕ) := trace (A^(2*n))

theorem t_zero : moments A 0 = Fintype.card V := by simp [moments]

theorem t_identity (ha : Aᵀ=A) (n : ℕ) :
    moments A n = trace ((A^n)ᵀ*A^n) := by
  rw [transpose_pow,ha,← pow_add,← two_mul]
  rfl

theorem t_nonneg (ha : Aᵀ=A) (n : ℕ) : 0 ≤ moments A n := by
  rw [t_identity ha,inner]
  exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => mul_self_nonneg _

theorem t_convex (ha : Aᵀ=A) (n : ℕ) :
    moments A (n+1)^2 ≤ moments A n * moments A (n+2) := by
  have h := frob (A^n) (A^(n+2))
  rw [← t_identity ha,← t_identity ha,transpose_pow,ha,← pow_add,
    show n+(n+2)=2*(n+1) from by omega] at h
  exact h

theorem pow_fix {u : V → ℝ} (h : A *ᵥ u = u) (n : ℕ) : A^n *ᵥ u = u := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ,← mulVec_mulVec,h,ih]

theorem trace_one_le [Nonempty V] (ha : Aᵀ=A) {u : V → ℝ}
    (hu : ∀ x, 0 < u x) (h : A *ᵥ u = u) (n : ℕ) :
    1 ≤ moments A n := by
  let d := ∑ j, u j ^ 2
  have hd : 0 < d := sum_pos (fun j _ => pow_pos (hu j) _) univ_nonempty
  have hr : ∀ i, u i ^ 2 ≤ (∑ j, ((A^n) i j)^2)*d := by
    intro i
    have hi : (∑ j, (A^n) i j * u j) = u i := congrFun (pow_fix h n) i
    exact (congrArg (fun x : ℝ => x^2) hi.symm).trans_le
      (sum_mul_sq_le_sq_mul_sq univ (fun j => (A^n) i j) u)
  apply le_of_mul_le_mul_right _ hd
  rw [one_mul,t_identity ha,inner,Finset.sum_mul]
  simpa only [pow_two,d] using sum_le_sum (s:=univ) (fun i _ => hr i)

theorem criterion [Nonempty V] (ha : Aᵀ=A) {u : V → ℝ}
    (hu : ∀ x, 0 < u x) (h : A *ᵥ u = u) {c : ℝ} (hc : 0 ≤ c)
    (n : ℕ) (hsmall : c^(n+1)*(Fintype.card V:ℝ) < 1) :
    c*trace (A^(2*n)) < trace (A^(2*(n+1))) := by
  by_contra! h'
  have ht := backward (moments A) (t_nonneg ha) (t_convex ha) c hc n h'
  rw [t_zero] at ht
  exact (trace_one_le ha hu h (n+1)).not_gt (ht.trans_lt hsmall)

end Turaudit.Reflect
