module

public import Audit.SymbolDecision

/-! Use the actual quotient of the verified equivalence relation. Evaluation of a class uses one fixed representative; agreement with any other representative has a bounded witness. -/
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

def relation : Setoid (Sym V) := ⟨Same f,equivalence D⟩

abbrev Carrier := Quotient (relation D)

def cls (r : Sym V) : Carrier D := Quotient.mk _ r

def rep (x : Carrier D) : Sym V := Quotient.out x

def val (w : World U) (x : Carrier D) := eval w (rep D x)

theorem represented (x : Carrier D) : cls D (rep D x)=x := Quotient.out_eq _

theorem cls_iff : cls D r=cls D s ↔ Same f r s :=
  ⟨fun h => Quotient.exact h,fun h => Quotient.sound h⟩

theorem val_cls (r : Sym V) : Cost f 512 (fun w => val D w (cls D r)=eval w r) :=
  (cls_iff D).mp (represented D _)

theorem apart {x y : Carrier D} (h : x≠y) :
    Cost f 512 (fun w => val D w x≠val D w y) := by
  apply contrary D
  intro hh
  apply h
  exact (represented D x).symm.trans (((cls_iff D).mpr hh).trans (represented D y))

theorem equal {x y : Carrier D} (h : Cost f n (fun w => val D w x=val D w y))
    (hn : n+512≤10000) : x=y := by
  by_contra he
  obtain ⟨w,h₁,h₂⟩ := (h.both (apart D he)).realize D.ok hn
  exact h₂ h₁

theorem finite : Finite (Carrier D) :=
  Finite.of_surjective (cls D) (fun x => ⟨rep D x,represented D x⟩)

instance carrierFintype : Fintype (Carrier D) := by
  have := finite D
  exact Fintype.ofFinite _

end Turaudit.Symbols
