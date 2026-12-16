module

public import Audit.InnerSize
public import Audit.PlaneLines

/-! Choose one line for each input and one reference line for the header. The choice of representatives is made before any batch is tested. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Inner
open Finset Local Readout
open scoped Classical
variable {k : ℕ} {R L J : Type} [Field R] [Field L] [Fintype J]

structure Roster (k : ℕ) (R L J : Type) where
  base : J
  pair : J → R × R
  inj : Function.Injective pair
  slots : J → PlaneModel.Slots k L

variable (P : Roster k R L J)

def Roster.arg (i : J) := (P.slots i).arg

def Roster.S := univ.image P.arg

omit [Field R] [Field L] in
theorem Roster.mem (i : J) : P.arg i∈P.S := Transport.on_image.mpr ⟨i,mem_univ _,rfl⟩

omit [Field R] [Field L] in
theorem Roster.found {x : L} (h : x∈P.S) : ∃ i, P.arg i=x := by
  obtain ⟨i,_,hi⟩ := Transport.on_image.mp h
  exact ⟨i,hi⟩

def Roster.rep (x : L) := if h : x∈P.S then (P.found h).choose else P.base

omit [Field R] [Field L] in
theorem Roster.chosen {x : L} (h : x∈P.S) : P.arg (P.rep x)=x := by
  rw [rep,dite_eq_left h]
  exact (P.found h).choose_spec

def Roster.data : Data L :=
  ⟨(P.slots P.base).head,P.S,fun x => (P.slots (P.rep x)).ent⟩

def Roster.key (i : J) : R × (Fin (k-118) → L) × ↥P.S :=
  ((P.pair i).1,(P.slots i).tail,⟨P.arg i,P.mem i⟩)

def Roster.named {K : Type} (φ : R → K) (i : J) : K × K :=
  (φ (P.pair i).1,φ (P.pair i).2)

end Turaudit.Inner
