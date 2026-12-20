module

public import Audit.EliminateExpand

/-! Kronecker substitution with base one larger than the number of available digits. The exponent of each product of selected coefficients has a unique decoding. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Eliminate
open Finset Matrix
open scoped Classical
variable {v r : ℕ}

def power (r : ℕ) (i : Fin v) := (r+1)^i.val

def encode (u : Pick v r) := ∑ i, power r i*(u i).val

theorem step (u : Pick (v+1) r) :
    encode u=(u 0).val+(r+1)*encode (fun i : Fin v => u i.succ) := by
  simp [encode,power,Fin.sum_univ_succ,Finset.mul_sum,pow_succ',mul_assoc]

theorem small (u : Pick v r) : encode u<(r+1)^v := by
  induction v with
  | zero => simp [encode]
  | succ v ih =>
    rw [step,pow_succ']
    have h := Nat.mul_le_mul_left (r+1) (ih (fun i => u i.succ))
    rw [Nat.mul_succ] at h
    have := (u 0).isLt
    omega

theorem injective : Function.Injective (encode (v:=v) (r:=r)) := by
  induction v with
  | zero => exact fun u w _ => Subsingleton.elim _ _
  | succ v ih =>
    intro u w h
    rw [step,step] at h
    have hz : (u 0).val=(w 0).val := by
      have he := congrArg (fun x => x%(r+1)) h
      simpa only [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt ((u 0).isLt.trans (Nat.lt_succ_self _)),
        Nat.mod_eq_of_lt ((w 0).isLt.trans (Nat.lt_succ_self _))] using he
    rw [hz] at h
    have he := ih (Nat.eq_of_mul_eq_mul_left (Nat.succ_pos _) (Nat.add_left_cancel h))
    funext i
    refine Fin.cases (Fin.ext hz) (fun j => ?_) i
    exact congrFun he j

end Turaudit.Eliminate
