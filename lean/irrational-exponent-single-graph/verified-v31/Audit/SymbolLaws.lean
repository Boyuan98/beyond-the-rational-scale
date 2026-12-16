module

public import Audit.SymbolOps

/-! Derive the additive and multiplicative laws from simultaneous evaluation. Each equality is decided against an explicit counter-decision, so the representatives of intermediate expressions need not be canonical in any model. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Symbols
open Finset Compare
open scoped Classical
variable {U Z Y : Type} {f : Compare.Labels U Z} {V : Finset U}
    {w : World U} {c : U} {p q : Pair V} {m n : ℕ}
variable {r s t : Sym V} {a : Form V}
variable [Fintype Y] {b : Op}
variable (D : Data f V Y)

def plus := op D .plus
def times := op D .times

theorem add_val (x y : Carrier D) :
    Cost f 1021 (fun w => val D w (plus D x y)=val D w x+val D w y) :=
  op_val D .plus x y

theorem mul_val (x y : Carrier D) :
    Cost f 1021 (fun w => val D w (times D x y)=val D w x*val D w y) :=
  op_val D .times x y

theorem associative (b : Op) (h : b=.plus ∨ b=.times) (x y z : Carrier D) :
    op D b (op D b x y) z=op D b x (op D b y z) := by
  refine equal D (((((op_val D b (op D b x y) z).both
    (op_val D b x (op D b y z))).both (op_val D b x y)).both (op_val D b y z)).map ?_) (by decide)
  intro w he
  rw [he.1.1.1,he.1.1.2,he.1.2,he.2]
  rcases h with rfl|rfl
  · exact add_assoc _ _ _
  · exact mul_assoc _ _ _

theorem zero_plus (x : Carrier D) : plus D (origin D) x=x := by
  refine equal D (((add_val D (origin D) x).both (origin_val D)).map ?_) (by decide)
  intro w he
  rw [he.1,he.2,zero_add]

theorem cancel (x : Carrier D) : plus D (opposite D x) x=origin D := by
  refine equal D ((((add_val D (opposite D x) x).both (opposite_val D x)).both
    (origin_val D)).map ?_) (by decide)
  intro w he
  rw [he.1.1,he.1.2,he.2,neg_add_cancel]

theorem commute (x y : Carrier D) : times D x y=times D y x := by
  refine equal D (((mul_val D x y).both (mul_val D y x)).map ?_) (by decide)
  intro w he
  rw [he.1,he.2,mul_comm]

theorem one_times (x : Carrier D) : times D (unit D) x=x := by
  refine equal D (((mul_val D (unit D) x).both (unit_val D)).map ?_) (by decide)
  intro w he
  rw [he.1,he.2,one_mul]

theorem distrib (x y z : Carrier D) :
    times D x (plus D y z)=plus D (times D x y) (times D x z) := by
  refine equal D (((((mul_val D x (plus D y z)).both (add_val D y z)).both
    (add_val D (times D x y) (times D x z))).both
    ((mul_val D x y).both (mul_val D x z))).map ?_) (by decide)
  intro w he
  rw [he.1.1.1,he.1.1.2,he.1.2,he.2.1,he.2.2,mul_add]

end Turaudit.Symbols
