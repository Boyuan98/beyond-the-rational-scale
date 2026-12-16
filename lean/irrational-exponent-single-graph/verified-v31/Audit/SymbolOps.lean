module

public import Audit.SymbolQuotient

/-! Define the operations on classes via fixed representatives. The equation for each operation costs at most a reduction and a decision. Reversal and reciprocal are total even if an unrelated world collapses a denominator. -/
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

def basis : {p : Pair V // p.1≠p.2} := by
  apply Classical.choice
  obtain ⟨x,hx,y,hy,hne⟩ := one_lt_card.mp D.code.two
  exact ⟨⟨(⟨x,hx⟩,⟨y,hy⟩),fun h => hne (congrArg Subtype.val h)⟩⟩

def origin := cls D (⟨(((basis D).val.1,(basis D).val.1),(basis D).val),(basis D).property⟩)
def unit := cls D (⟨((basis D).val,(basis D).val),(basis D).property⟩)

def op (b : Op) (x y : Carrier D) : Carrier D :=
  cls D (Classical.choose (reduce D b (rep D x) (rep D y)))

def reverse (r : Sym V) : Sym V := ⟨((num r).swap,den r),r.property⟩

def swap (r : Sym V) : Sym V :=
  if h : (num r).1=(num r).2 then r else ⟨(den r,num r),h⟩

def opposite (x : Carrier D) := cls D (reverse (rep D x))
def recip (x : Carrier D) := cls D (swap (rep D x))

theorem eval_reverse (w : World U) (r : Sym V) : eval w (reverse r) = -eval w r := by
  simp [eval,diff,reverse,num,den,←neg_div]

theorem eval_swap (w : World U) (r : Sym V) : eval w (swap r) = (eval w r)⁻¹ := by
  unfold swap
  split
  · next h => simp [eval,diff,h]
  · simp [eval,num,den,inv_div]

theorem origin_val : Cost f 512 (fun w => val D w (origin D)=0) := by
  unfold origin
  apply (val_cls D _).map
  intro w h
  rw [h]
  simp [eval,num,diff]

theorem unit_val : Cost f 513 (fun w => val D w (unit D)=1) := by
  unfold unit
  apply ((val_cls D _).both (nz f (basis D).property)).map
  intro w h
  rw [h.1]
  exact div_self h.2

theorem opposite_val (x : Carrier D) :
    Cost f 512 (fun w => val D w (opposite D x) = -val D w x) :=
  (val_cls D (reverse (rep D x))).map fun w h => h.trans (eval_reverse w _)

theorem recip_val (x : Carrier D) :
    Cost f 512 (fun w => val D w (recip D x) = (val D w x)⁻¹) :=
  (val_cls D (swap (rep D x))).map fun w h => h.trans (eval_swap w _)

theorem op_val (b : Op) (x y : Carrier D) :
    Cost f 1021 (fun w => val D w (op D b x y) = calcOp b (val D w x) (val D w y)) := by
  have he := reduce D b (rep D x) (rep D y)
  exact ((val_cls D (Classical.choose he)).both (Classical.choose_spec he)).map
    (fun _ h => h.1.trans h.2)

end Turaudit.Symbols
