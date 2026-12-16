module

public import Audit.SymbolField

/-! The set of ratios contains an injective copy of the selected indices for every admissible choice of reference pair. Distinct quotient elements cannot yield the same non-diagonal ordered collision. -/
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

def coord (z : Pair V) (h : z.1≠z.2) (x y : ↥V) : Carrier D :=
  cls D ⟨((x,y),z),h⟩

theorem coord_val (z : Pair V) (h : z.1≠z.2) (x y : ↥V) :
    Cost f 512 (fun w => val D w (coord D z h x y)=(w.X x.val-w.X y.val)/diff w z) :=
  val_cls D ⟨((x,y),z),h⟩

theorem coord_inj (z : Pair V) (h : z.1≠z.2) (y : ↥V) :
    Function.Injective (fun x => coord D z h x y) := by
  intro x x' hh
  apply Subtype.ext
  apply D.ok.distinct (n:=512+1) _ (by decide)
  have he : Same f (⟨((x,y),z),h⟩ : Sym V) ⟨((x',y),z),h⟩ := (cls_iff D).mp hh
  apply (Cost.both he (nz f h)).map
  intro w hw
  have hi : (w.X x.val-w.X y.val)/diff w z=(w.X x'.val-w.X y.val)/diff w z := hw.1
  have ht := mul_right_cancel₀ hw.2 ((div_eq_div_iff hw.2 hw.2).mp hi)
  simpa only [sub_add_cancel] using congrArg (fun a => a+w.X y.val) ht

theorem lower : V.card ≤ Fintype.card (Carrier D) := by
  rw [←Fintype.card_coe]
  exact Fintype.card_le_of_injective _ (coord_inj D _ (basis D).property (basis D).val.1)

def color (x : Carrier D) := D.code.tag (form .minus (rep D x) (rep D 0))

theorem one_class {x y : Carrier D} (hx : color D x p=color D x q)
    (hy : color D y p=color D y q) (hne : p≠q) : x=y := by
  have h₁ := collapse D (b:=.minus) (r:=rep D x) (s:=rep D 0) hx hne
  have h₂ := collapse D (b:=.minus) (r:=rep D y) (s:=rep D 0) hy hne
  refine equal D ((h₁.both h₂).map ?_) (by decide)
  intro w he
  have ht : val D w x-val D w 0=val D w y-val D w 0 := he.1.symm.trans he.2
  simpa only [sub_add_cancel] using congrArg (fun a => a+val D w 0) ht

end Turaudit.Symbols
