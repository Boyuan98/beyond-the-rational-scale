import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Perm
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Elementary counting and the unnormalized permutation Hamming distance
All counts here are finite natural numbers.
-/

namespace KWZ.Stability
open Finset Equiv
open scoped Classical

variable {X Y : Type*} [Fintype X] [Fintype Y]

noncomputable def cost (p : Prop) : ℕ := if p then 0 else 1
noncomputable def err (p : X → Prop) : ℕ := ∑ x, cost (p x)

lemma cost_mono {p q : Prop} (h : p → q) : cost q ≤ cost p := by
  unfold cost
  split <;> split <;> simp_all

lemma err_mono {p q : X → Prop} (h : ∀ x, p x → q x) : err q ≤ err p :=
  sum_le_sum fun x _ => cost_mono (h x)

lemma err_and (p q : X → Prop) :
    err (fun x => p x ∧ q x) ≤ err p + err q := by
  unfold err
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro x _
  by_cases hp : p x <;> by_cases hq : q x <;> simp [cost,hp,hq]

lemma err_compl (p : X → Prop) :
    err p + err (fun x => ¬p x) = Fintype.card X := by
  unfold err
  rw [← sum_add_distrib]
  calc
    _ = ∑ _ : X, (1:ℕ) := by
      apply sum_congr rfl
      intro x _
      by_cases h : p x <;> simp [cost,h]
    _ = _ := by simp

lemma err_equiv (e : X ≃ Y) (p : Y → Prop) :
    err (fun x => p (e x)) = err p := by
  exact e.sum_comp (fun y => cost (p y))

lemma err_some {p : X → Prop} (h : err p < Fintype.card X) : ∃ x, p x := by
  by_contra! he
  simp [err, cost, he] at h

lemma err_const (p : X → Prop) (h : ∀ x, p x) : err p = 0 := by
  simp [err,cost,h]

lemma err_prod (p : X × Y → Prop) :
    err p = ∑ x, err (fun y => p (x,y)) := by
  unfold err
  rw [Fintype.sum_prod_type]

lemma err_markov (p : X × Y → Prop) (t : ℕ) :
    (t+1) * err (fun x => err (fun y => p (x,y)) ≤ t) ≤ err p := by
  rw [err_prod p, err, mul_sum]
  apply sum_le_sum
  intro x _
  unfold cost
  split
  · simp
  · simp; omega

lemma inj_count {p : X → Prop} (f : X → Y)
    (hf : ∀ x y, p x → p y → f x = f y → x = y) :
    Fintype.card X ≤ Fintype.card Y + err p := by
  have he : err (fun x => ¬p x) = #(univ.filter p) := by
    calc
      _ = ∑ _ ∈ univ.filter p, (1:ℕ) := by
        rw [err, sum_filter]
        apply sum_congr rfl
        intro x _
        by_cases h : p x <;> simp [h,cost]
      _ = _ := by simp
  have hi : Set.InjOn f (↑(univ.filter p)) := by
    intro a ha b hb hab
    exact hf a b (mem_filter.mp ha).2 (mem_filter.mp hb).2 hab
  have hu := card_le_univ ((univ.filter p).image f)
  rw [card_image_of_injOn hi] at hu
  have := err_compl p
  omega

lemma err_swap (p : X → Y → Prop) :
    (∑ x, err (p x)) = ∑ y, err (fun x => p x y) := by
  unfold err
  exact sum_comm

/-- A double count with rows almost full and columns bounded by injectivity. -/
lemma packing {K : Type*} [Fintype K] (p : K → X → Prop) (f : K → X → Y) (d : ℕ)
    (hrow : ∀ k, err (p k) ≤ d)
    (hcol : ∀ x a b, p a x → p b x → f a x = f b x → a = b) :
    Fintype.card K * Fintype.card X ≤
      Fintype.card X * Fintype.card Y + Fintype.card K * d := by
  have hc := sum_le_sum (s := univ) (fun x _ =>
    inj_count (p := fun k => p k x) (fun k => f k x) (hcol x))
  have hr := sum_le_sum (s := univ) (fun k _ => hrow k)
  rw [sum_add_distrib, ← err_swap p] at hc
  simp only [sum_const,card_univ,smul_eq_mul] at hc hr
  rw [mul_comm (Fintype.card K) (Fintype.card X)]
  exact hc.trans (Nat.add_le_add_left hr _)

noncomputable def ham (p q : Perm X) := err (fun x => p x = q x)

lemma ham_symm (p q : Perm X) : ham p q = ham q p := by
  simp only [ham, eq_comm]

@[simp] lemma ham_self (p : Perm X) : ham p p = 0 := err_const _ (fun _ => rfl)

lemma ham_tri (p q r : Perm X) : ham p r ≤ ham p q + ham q r :=
  le_trans (err_mono (p := fun x => p x = q x ∧ q x = r x)
    (fun _ h => h.1.trans h.2)) (err_and _ _)

@[simp] lemma ham_left (s p q : Perm X) : ham (s * p) (s * q) = ham p q := by
  simp only [ham, Perm.mul_apply, EmbeddingLike.apply_eq_iff_eq]

@[simp] lemma ham_right (s p q : Perm X) : ham (p * s) (q * s) = ham p q :=
  err_equiv s (fun x => p x = q x)

lemma ham_mul (a b c d : Perm X) :
    ham (a*b) (c*d) ≤ ham a c + ham b d := by
  simpa only [ham_left,ham_right] using ham_tri (a*b) (c*b) (c*d)

lemma ham_inv (p q : Perm X) : ham p⁻¹ q⁻¹ = ham p q := by
  rw [← ham_left p, ← ham_right q, mul_inv_cancel, one_mul, mul_assoc,
    inv_mul_cancel, mul_one, ham_symm]

end KWZ.Stability
