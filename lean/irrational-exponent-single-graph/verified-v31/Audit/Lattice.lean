module

public import Audit.Arithmetic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Nat.Sqrt
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! All sizes and strict inequalities for the box in §3.2 in natural numbers.
Here A is the dimension over the prime field (s or r*s). -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Box
open Finset
variable {A p B : ℕ}

theorem side_length (ha : 6 ≤ A) (hp : A^10 < p) :
    let B := Nat.sqrt (p/A)
    0 < B ∧ A*B^2 ≤ p ∧ p^A ≤ (B^(A-1))^3 := by
  let b := Nat.sqrt (p/A)
  have hA : 0 < A := by omega
  have h0 : 0 < p := by omega
  have hb : 1 ≤ b := Nat.le_sqrt.mpr ((Nat.le_div_iff_mul_le hA).mpr
    (by simpa using ((Nat.le_self_pow (by decide : 10 ≠ 0) A).trans hp.le)))
  have hs : A*b^2 ≤ p := by
    rw [mul_comm]
    exact (Nat.le_div_iff_mul_le hA).mp (Nat.le_sqrt'.mp le_rfl)
  have hu : p < (b+1)*(b+1)*A := by
    exact (Nat.div_lt_iff_lt_mul hA).mp (Nat.lt_succ_sqrt _)
  have hbox : p ≤ 4*A*b^2 := by
    apply hu.le.trans
    calc
      _ ≤ 4*b^2*A := Nat.mul_le_mul_right _ (by nlinarith)
      _ = _ := by ring
  have hcap : (4*A)^5 ≤ p := by
    calc
      _ ≤ (A^2)^5 := Nat.pow_le_pow_left (by nlinarith) 5
      _ = A^10 := by rw [← pow_mul]
      _ ≤ _ := hp.le
  have hsmall : p^2 ≤ b^5 := by
    apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
    apply Nat.le_of_mul_le_mul_left _ h0
    calc
      _ = p^5 := by ring
      _ ≤ (4*A*b^2)^5 := Nat.pow_le_pow_left hbox 5
      _ = (4*A)^5*(b^5)^2 := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ hcap
  refine ⟨hb,hs,?_⟩
  apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
  change (p^A)^2 ≤ ((b^(A-1))^3)^2
  calc
    _ = (p^2)^A := by rw [← pow_mul,← pow_mul,mul_comm]
    _ ≤ (b^5)^A := Nat.pow_le_pow_left hsmall A
    _ ≤ _ := by
      simp only [← pow_mul]
      exact Nat.pow_le_pow_right hb (by omega)

def gap (x y : Fin B) := x.val - y.val + (y.val - x.val)

theorem gap_lt (x y : Fin B) : gap x y < B := by unfold gap;omega

theorem gap_pos {x y : Fin B} (h : x ≠ y) : 0 < gap x y := by unfold gap;omega

theorem gap_cast {R : Type*} [CommRing R] (x y : Fin B) :
    (gap x y:R)^2 = ((x.val:R)-y.val)^2 := by
  unfold gap
  rcases le_total x.val y.val with h|h
  · rw [Nat.sub_eq_zero_of_le h,zero_add,Nat.cast_sub h]
    ring
  · rw [Nat.sub_eq_zero_of_le h,add_zero,Nat.cast_sub h]

theorem modular_distance (hb : 0 < B) (hsize : A*B^2 ≤ p)
    {x y : Fin (A-1) → Fin B} (h : x ≠ y) :
    (∑ i, (((x i).val:ZMod p)-(y i).val)^2) ≠ 0 := by
  obtain ⟨j,hj⟩ : ∃ i, x i ≠ y i := by
    by_contra! hn
    exact h (funext hn)
  let v := ∑ i, gap (x i) (y i)^2
  have hp : 0 < v := lt_of_lt_of_le (pow_pos (gap_pos hj) 2)
    (single_le_sum (f:=fun i => gap (x i) (y i)^2) (fun _ _ => Nat.zero_le _) (mem_univ j))
  have hA : 1 < A := by have := j.isLt;omega
  have hv : v < p := by
    calc
      _ ≤ ∑ _ : Fin (A-1), B^2 :=
        sum_le_sum fun i _ => Nat.pow_le_pow_left (gap_lt (x i) (y i)).le _
      _ = (A-1)*B^2 := by simp
      _ < A*B^2 := Nat.mul_lt_mul_of_pos_right (by omega) (by positivity)
      _ ≤ _ := hsize
  have hn : (v:ZMod p) ≠ 0 := fun hh => hv.not_ge
    (Nat.le_of_dvd hp ((ZMod.natCast_eq_zero_iff v p).mp hh))
  unfold v at hn
  simpa only [Nat.cast_sum,Nat.cast_pow,gap_cast] using hn

end Turaudit.Box
