module

public import Audit.SymbolCollisions

/-! The five kinds of field fact in the consistency definition. A batch is compiled into one finite set of comparisons before the model is chosen. The model need not receive a field embedding of the whole quotient. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Symbols
open Finset Compare
open scoped Classical
inductive Fact (K : Type) where
  | zero
  | one
  | add (x y : K)
  | mul (x y : K)
  | ne (x y : K) (h : x≠y)

def Fact.holds {K L : Type} [Field K] [Field L] (φ : K → L) : Fact K → Prop
  | .zero => φ 0=0
  | .one => φ 1=1
  | .add x y => φ (x+y)=φ x+φ y
  | .mul x y => φ (x*y)=φ x*φ y
  | .ne x y _ => φ x≠φ y

variable {U Z Y : Type} {f : Compare.Labels U Z} {V : Finset U}
    {w : World U} {c : U} {p q : Pair V} {m n : ℕ}
variable {r s t : Sym V} {a : Form V}
variable [Fintype Y] {b : Op}
variable (D : Data f V Y)

theorem fact (a : Fact (Carrier D)) : Cost f 1021 (fun w => a.holds (val D w)) := by
  cases a with
  | zero => exact zero_fact D
  | one => exact one_fact D
  | add x y => exact add_fact D x y
  | mul x y => exact mul_fact D x y
  | ne x y h => exact ne_fact D h

theorem facts (T : Finset (Fact (Carrier D))) :
    Cost f (T.card*1021) (fun w => ∀ a∈T, a.holds (val D w)) :=
  Cost.group (A:=fun a w => a.holds (val D w)) (fun a _ => fact D a)

theorem denominator (r : Sym V) : Cost f 513 (fun w =>
    diff w (den r)≠0 ∧ val D w (cls D r) = diff w (num r)/diff w (den r)) :=
  (defined f r).both (val_cls D r)

theorem coord_def (z : Pair V) (h : z.1≠z.2) (x y : ↥V) :
    Cost f 513 (fun w => diff w z≠0 ∧
      val D w (coord D z h x y)=(w.X x.val-w.X y.val)/diff w z) :=
  (nz f h).both (coord_val D z h x y)

end Turaudit.Symbols
