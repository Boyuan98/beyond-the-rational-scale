module

public import Audit.TraceGram
public import Mathlib.Data.Fin.Tuple.Basic

/-! Expand an ordered matrix product over choices of darts. A dart is
an individual oriented edge, so parallel edges remain distinct. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Walk
open Finset Matrix Reflect
open scoped Classical

variable {V E : Type*} [Fintype V] [DecidableEq V]

def product : ℕ → (ℕ → Mat V) → Mat V
  | 0, _ => 1
  | n+1, f => f 0 * product n (fun i => f (i+1))

def word (W : E → Mat V) : ∀ {n : ℕ}, (Fin n → E) → Mat V
  | 0, _ => 1
  | n+1, f => W (f 0) * word W (n:=n) (fun i => f i.succ)

def permits (m : ℕ → E → Prop) {n : ℕ} (d : Fin n → E) := ∀ j, m j.val (d j)

theorem permits_cons (m : ℕ → E → Prop) {n : ℕ} (e : E) (d : Fin n → E) :
    permits m (Fin.cons (α:=fun _ => E) e d) ↔
      m 0 e ∧ permits (fun k => m (k+1)) d := by
  constructor
  · intro h
    exact ⟨by simpa using h 0,fun i => by simpa using h i.succ⟩
  · rintro ⟨h,ht⟩ j
    cases j using Fin.cases with
    | zero => simpa using h
    | succ j => simpa using ht j

theorem word_cons (W : E → Mat V) {n : ℕ} (e : E) (d : Fin n → E) :
    word W (Fin.cons (α:=fun _ => E) e d) = W e * word W d := by
  simp only [word, Fin.cons_zero, Fin.cons_succ]

variable [Fintype E] (W : E → Mat V)

def trans (q : E → Prop) := ∑ e with q e, W e

theorem expand (n : ℕ) (m : ℕ → E → Prop) :
    (∑ d : Fin n → E, if permits m d then word W d else 0) =
      product n (fun j => trans W (m j)) := by
  induction n generalizing m with
  | zero =>
    have h : ∀ d : Fin 0 → E, permits m d := fun d j => Fin.elim0 j
    simp [h,word,product]
  | succ n ih =>
    let e := Fin.consEquiv (n:=n) (fun _ => E)
    let f := fun d : Fin (n+1) → E => if permits m d then word W d else 0
    change (∑ d, f d) = _
    rw [← Fintype.sum_equiv e (fun x => f (e x)) f (fun _ => rfl),Fintype.sum_prod_type]
    rw [product,← ih (fun j => m (j+1))]
    unfold trans
    rw [Finset.sum_filter,Matrix.sum_mul]
    apply sum_congr rfl
    intro a _
    rw [Matrix.mul_sum]
    apply sum_congr rfl
    intro d _
    change (if permits m (Fin.cons (α:=fun _ => E) a d) then
      word W (Fin.cons (α:=fun _ => E) a d) else 0) = _
    rw [word_cons,permits_cons]
    by_cases h : m 0 a
    · by_cases h' : permits (fun j => m (j+1)) d <;> simp [h,h']
    · simp [h]

theorem weight_sum (n : ℕ) (m : ℕ → E → Prop) :
    (∑ d : Fin n → E with permits m d, trace (word W d)) =
      trace (product n (fun j => trans W (m j))) := by
  rw [← expand,trace_sum,Finset.sum_filter]
  apply sum_congr rfl
  intro d _
  split <;> simp

theorem uniform (n : ℕ) (A : Mat V) : product n (fun _ => A) = A^n := by
  induction n with
  | zero => simp [product]
  | succ n ih => rw [product,ih,pow_succ']

theorem total (n : ℕ) :
    (∑ d : Fin n → E, trace (word W d)) = trace ((∑ e, W e)^n) := by
  have h := weight_sum W n (fun _ _ => True)
  have ha : ∀ d : Fin n → E, permits (fun _ _ => True) d := fun _ _ => trivial
  simpa [ha,trans,uniform] using h

end Turaudit.Walk
