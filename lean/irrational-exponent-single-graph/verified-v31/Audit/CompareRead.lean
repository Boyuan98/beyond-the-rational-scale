module

public import Audit.CompareSupport

/-! Read all active comparisons on the same chart of one diagram. Reverse both sides of difference and ratio comparisons as in the proof. Nothing forces the inverse implication from equality of values to equality of labels. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Compare
open Finset Catalog
open scoped Classical
variable {U Z I : Type} {f : Labels U Z} {b : Bool} {p q : U × U} {x y : U}
    {S : Finset (Atom U)} {n m k : ℕ} {w : World U} {P Q R : World U → Prop}
variable {A E P₀ L : Type} {V : Finset U} {t : Wire.Forest ↥V E P₀ L} {M : Model}
variable {h : Named S V} {hi : Function.Injective (ForestFill.slot t)} {hr : Wire.Rooted t}

def read {u : Script A (↥V) E P₀ L} (d : Diagram M u) : World U where
  M := M
  X x := if hx : x∈V then d.value ⟨x,hx⟩ else 1
  nz x := by
    split
    · exact d.nonzero _
    exact one_ne_zero

theorem read_name {u : Script A (↥V) E P₀ L} (d : Diagram M u) (x : ↥V) :
    (read d).X x.val=d.value x := by
  change (if hx : x.val∈V then d.value ⟨x.val,hx⟩ else 1)=_
  exact dite_eq_left x.property

theorem read_arg (d : Diagram M (packed f h t hi hr)) (a : ↥S) (j : Fin 4) :
    (read d).X (args a.val j)=d.value (arg h a j) := read_name d (arg h a j)

theorem reverse {v : Fin 4 → U}
    (he : equation b (w.X ∘ v)) : w.eval b (v 0,v 1)=w.eval b (v 2,v 3) := by
  cases b
  · change w.X (v 1)-w.X (v 0)=w.X (v 3)-w.X (v 2) at he
    change w.X (v 0)-w.X (v 1)=w.X (v 2)-w.X (v 3)
    simpa only [neg_sub] using congrArg Neg.neg he
  · change w.X (v 1)/w.X (v 0)=w.X (v 3)/w.X (v 2) at he
    change w.X (v 0)/w.X (v 1)=w.X (v 2)/w.X (v 3)
    simpa only [inv_div] using congrArg Inv.inv he

theorem meets (d : Diagram M (packed f h t hi hr)) : Meets f (read d) S := by
  intro a ha
  let j : ↥S := ⟨a,ha⟩
  constructor
  · intro e
    change (read d).X (args j.val 0)=(read d).X (args j.val 2) at e
    rw [read_arg,read_arg] at e
    exact congrArg Subtype.val (d.injective e)
  · intro hl
    apply reverse (v:=args a)
    have he := d.fact j
    have hu : (packed f h t hi hr).arg j=arg h j := ite_eq_left hl
    rw [hu] at he
    have hz : (read d).X ∘ args a=d.value ∘ arg h j := funext (read_arg d j)
    rw [hz]
    exact he

end Turaudit.Compare
