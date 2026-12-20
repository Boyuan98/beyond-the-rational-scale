module

public import Audit.WalkExpansion

/-! A positive term in the trace expansion really is a closed walk.
The edge and state alphabets will be tested separately. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Walk
open Finset Matrix Reflect

variable {V E : Type*} [Fintype V] [DecidableEq V] {n : ℕ}

structure Chain (src dst : E → V) (d : Fin n → E) (x y : V) : Prop where
  nil : n=0 → x=y
  first : ∀ i : Fin n, i.val=0 → src (d i)=x
  last : ∀ i : Fin n, i.val+1=n → dst (d i)=y
  succ : ∀ i j : Fin n, i.val+1=j.val → dst (d i)=src (d j)

def follows (src dst : E → V) (d : Fin n → E) :=
  ∀ i j : Fin n, i.val+1=j.val ∨ (i.val+1=n ∧ j.val=0) → dst (d i)=src (d j)

variable {src dst : E → V} {W : E → Mat V}

theorem word_nonneg (h : ∀ e, Nonneg (W e)) (d : Fin n → E) : Nonneg (word W d) := by
  induction n with
  | zero =>
    intro i j
    rw [word,Matrix.one_apply]
    split <;> simp
  | succ n ih =>
    intro i j
    rw [word,Matrix.mul_apply]
    exact sum_nonneg fun k _ => mul_nonneg (h _ _ _) (ih _ _ _)

theorem weight_nonneg (h : ∀ e, Nonneg (W e)) (d : Fin n → E) :
    0 ≤ trace (word W d) :=
  sum_nonneg (fun i _ => word_nonneg h d i i)

theorem as_chain (hp : ∀ e x y, W e x y ≠ 0 → src e=x ∧ dst e=y)
    {x y : V} {d : Fin n → E} (hd : word W d x y ≠ 0) : Chain src dst d x y := by
  induction n generalizing x with
  | zero =>
    rw [word,Matrix.one_apply] at hd
    refine ⟨fun _ => ?_,fun i => Fin.elim0 i,fun i => Fin.elim0 i,fun i => Fin.elim0 i⟩
    by_contra hn
    simp [hn] at hd
  | succ n ih =>
    rw [word,Matrix.mul_apply] at hd
    obtain ⟨z,_,hz⟩ := exists_ne_zero_of_sum_ne_zero hd
    obtain ⟨hs,ht⟩ := hp _ _ _ (left_ne_zero_of_mul hz)
    have h := ih (right_ne_zero_of_mul hz)
    refine ⟨by omega,?_,?_,?_⟩
    · intro i hi
      have he : i=0 := Fin.ext hi
      exact he.symm ▸ hs
    · intro i
      cases i using Fin.cases with
      | zero =>
        intro he
        exact ht.trans (h.nil (by simp at he;omega))
      | succ i =>
        intro he
        exact h.last i (by simpa using he)
    · intro i j hij
      cases j using Fin.cases with
      | zero => simp at hij
      | succ j =>
        cases i using Fin.cases with
        | zero =>
          have hj : j.val=0 := by simp at hij;omega
          exact ht.trans (h.first j hj).symm
        | succ i =>
          exact h.succ i j (by simpa using hij)

theorem as_closed (hp : ∀ e x y, W e x y ≠ 0 → src e=x ∧ dst e=y)
    {d : Fin n → E} (hd : trace (word W d) ≠ 0) : follows src dst d := by
  unfold trace at hd
  obtain ⟨x,_,hx⟩ := exists_ne_zero_of_sum_ne_zero hd
  have hh := as_chain hp (d:=d) (x:=x) (y:=x) hx
  intro i j hij
  rcases hij with h|⟨hi,hj⟩
  · exact hh.succ i j h
  · exact (hh.last i hi).trans (hh.first j hj).symm

end Turaudit.Walk
