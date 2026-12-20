module

public import Audit.WalkExpansion

/-! Counts at two prescribed positions in the same rooted word.
For state labels the marked step restricts its source, giving P*A. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Walk
open Finset Matrix Reflect
open scoped Classical
variable {V E : Type*} [Fintype V] [DecidableEq V] (A B : Mat V)

theorem once {n i k : ℕ} (h : i+1+k=n) :
    product n (fun t => if t=i then B else A) = A^i*B*A^k := by
  induction i generalizing n with
  | zero =>
    have hn : n=k+1 := by omega
    rw [hn,product]
    simp [uniform]
  | succ i ih =>
    obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    rw [product]
    simp only [Nat.zero_ne_add_one,↓reduceIte,Nat.add_right_cancel_iff]
    rw [ih (n:=m) (by omega),pow_succ' A i]
    simp only [Matrix.mul_assoc]

theorem twice {n i j g k : ℕ} (h : i+1+g=j) (h' : j+1+k=n) :
    product n (fun t => if t=i ∨ t=j then B else A) = A^i*B*A^g*B*A^k := by
  induction i generalizing n j with
  | zero =>
    have hj : j=g+1 := by omega
    have hn : n=g+1+k+1 := by omega
    rw [hn,hj,product]
    simp only [true_or,↓reduceIte,Nat.succ_ne_zero,
      false_or,Nat.add_right_cancel_iff,pow_zero,one_mul]
    rw [once A B (i:=g) (k:=k) rfl]
    simp only [Matrix.mul_assoc]
  | succ i ih =>
    obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    obtain ⟨p,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
    rw [product]
    simp only [Nat.succ_eq_add_one,Nat.zero_ne_add_one,or_self,↓reduceIte,Nat.add_right_cancel_iff]
    rw [ih (n:=m) (j:=p) (by omega) (by omega),pow_succ' A i]
    simp only [Matrix.mul_assoc]

variable [Fintype E]

def twoMask {n : ℕ} (i j : Fin n) (q : E → Prop) (t : ℕ) :=
  if t=i.val ∨ t=j.val then q else fun _ => True

omit [Fintype E] in
theorem permits_two {n : ℕ} (i j : Fin n) (q : E → Prop) (d : Fin n → E) :
    permits (twoMask i j q) d ↔ q (d i) ∧ q (d j) := by
  constructor
  · intro h
    exact ⟨by simpa [twoMask] using h i, by simpa [twoMask] using h j⟩
  · rintro ⟨hi,hj⟩ t
    unfold twoMask
    split
    · next h => rcases h with h|h
                · exact (Fin.ext h).symm ▸ hi
                · exact (Fin.ext h).symm ▸ hj
    · trivial

def marked (W : E → Mat V) {n : ℕ} (i j : Fin n) (q : E → Prop) :=
  ∑ d : Fin n → E with q (d i) ∧ q (d j), trace (word W d)

theorem trace_marked (W : E → Mat V) {n : ℕ} (i j : Fin n) (q : E → Prop)
    {g k : ℕ} (h : i.val+1+g=j.val) (h' : j.val+1+k=n) :
    marked W i j q = pair (∑ e, W e) (trans W q) g (k+i.val) := by
  have h1 := weight_sum W n (twoMask i j q)
  have h2 : (fun t => trans W (twoMask i j q t)) =
      (fun t => if t=i.val ∨ t=j.val then trans W q else ∑ e, W e) := by
    funext t
    unfold twoMask
    split <;> simp [trans]
  rw [h2,twice _ _ h h'] at h1
  have h3 : marked W i j q =
      ∑ d : Fin n → E with permits (twoMask i j q) d, trace (word W d) := by
    unfold marked
    apply sum_congr _ (fun _ _ => rfl)
    ext d
    simp only [mem_filter,permits_two]
  rw [h3,h1]
  generalize (∑ e, W e) = M
  unfold pair
  simp only [pow_add,Matrix.mul_assoc]
  rw [trace_mul_comm (M^i.val)]
  simp only [Matrix.mul_assoc]

theorem state_mark {n : ℕ} (i j : Fin n) (W : E → Mat V) (q : E → Prop)
    (P : Mat V) (hP : trans W q = P*(∑ e, W e))
    {g k : ℕ} (h : i.val+1+g=j.val) (h' : j.val+1+k=n) :
    marked W i j q = pair (∑ e, W e) P (g+1) (k+i.val+1) := by
  rw [trace_marked W i j q h h',hP]
  generalize (∑ e, W e) = M
  unfold pair
  rw [pow_succ' M g,pow_succ' M (k+i.val)]
  simp only [Matrix.mul_assoc]

end Turaudit.Walk
