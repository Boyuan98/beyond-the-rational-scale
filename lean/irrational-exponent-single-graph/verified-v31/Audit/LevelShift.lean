module

public import Audit.QEForm
public import Audit.OuterOrder
public import Audit.PlaneAbundance

/-! Variant with variable common levels. Taking cyclic sums keeps every orbit value inside the designated base field. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Level
open Finset PlaneModel QE
open scoped Classical
variable {k : ℕ} {R K : Type} [CommRing R] [Field K]

abbrev Coord (k : ℕ) := Fin k × Bool
abbrev System (k : ℕ) := Fin 117 → MvPolynomial (Coord k) ℤ
abbrev Blocks (k : ℕ) (K : Type) := Fin k → K × K

def flatten (x : Blocks k R) (j : Coord k) := if j.2 then (x j.1).2 else (x j.1).1

def twist (τ : K ≃+* K) (p : K × K) : Blocks k K :=
  fun j => ((τ^j.val) p.1,(τ^j.val) p.2)

variable [NeZero k]

def shift (t : Fin k) (x : Blocks k R) : Blocks k R := fun j => x (t+j)

def score (f : System k) (x : Blocks k R) (i : Fin 117) : R :=
  ∑ t : Fin k, value (flatten (shift t x)) (f i)

theorem rotate (f : System k) (x : Blocks k R) (t : Fin k) : score f (shift t x)=score f x := by
  funext i
  unfold score
  apply Eq.trans _ (Equiv.sum_comp (Equiv.addLeft t) (fun j => value (flatten (shift j x)) (f i)))
  apply sum_congr rfl
  intro j _
  rw [show shift j (shift t x)=shift (t+j) x from funext fun i => by simp [shift,add_assoc]]
  rfl

theorem advance {τ : K ≃+* K} (ho : τ^k=1) (hk : 1<k) (j : Fin k) (x : K) :
    τ ((τ^j.val) x)=(τ^((1+j:Fin k).val)) x := by
  have he : (1:Fin k).val=1 := (Fin.val_one' _).trans (Nat.mod_eq_of_lt hk)
  have h : τ^((1+j:Fin k).val)=τ*τ^j.val := by
    rw [Fin.val_add,he,←pow_succ',Nat.add_comm j.val 1]
    conv_rhs => rw [←Nat.mod_add_div (1+j.val) k,pow_add,pow_mul,ho,one_pow,mul_one]
  rw [h]
  rfl

end Turaudit.Level
