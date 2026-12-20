module

public import Audit.CatalogLocal

/-! Relabel the five finite sorts by arbitrary equivalences. Repeated arguments retain their names; a leaf cannot gain a second owner. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Catalog
open SimpleGraph Finset PG Module Selector
open scoped Classical
variable {A X E P L : Type} {n m : ℕ}
variable {u : Script A X E P L} {M : Model} {C : Set Model}
variable {A' X' E' P' L' : Type} (α : A ≃ A') (ξ : X ≃ X') (ε : E ≃ E') (π : P ≃ P')
    (ζ : L ≃ L')

def relabelTree (t : Wire.Forest X E P L) : Wire.Forest X' E' P' L' where
  first e := ξ (t.first (ε.symm e))
  second e := ξ (t.second (ε.symm e))
  root e := (t.root (ε.symm e)).map π
  parent j := (t.parent (π.symm j)).map ζ

theorem slot_rename (t : Wire.Forest X E P L) (e : E') (d : Bool) :
    ForestFill.slot (relabelTree ξ ε π ζ t) (e,d) =
      ξ (ForestFill.slot t (ε.symm e,d)) := by
  cases d <;> rfl

theorem relabel_inj (u : Script A X E P L) :
    Function.Injective (ForestFill.slot (relabelTree ξ ε π ζ u.tree)) := by
  rintro ⟨e,b⟩ ⟨f,c⟩ h
  rw [slot_rename,slot_rename] at h
  obtain ⟨he,hd⟩ := Prod.mk.inj (u.apart (ξ.injective h))
  exact Prod.ext (ε.symm.injective he) hd

theorem relabel_roots (u : Script A X E P L) : Wire.Rooted (relabelTree ξ ε π ζ u.tree) := by
  constructor
  · intro j
    obtain ⟨e,he⟩ := u.rooted.1 (π.symm j)
    exact ⟨ε e,by simp [relabelTree,he]⟩
  · intro l
    obtain ⟨j,hj⟩ := u.rooted.2 (ζ.symm l)
    exact ⟨π j,by simp [relabelTree,hj]⟩

def relabel (u : Script A X E P L) : Script A' X' E' P' L' where
  kind j := u.kind (α.symm j)
  arg j d := ξ (u.arg (α.symm j) d)
  tree := relabelTree ξ ε π ζ u.tree
  apart := relabel_inj ξ ε π ζ u
  rooted := relabel_roots ξ ε π ζ u

def toDot : Dot X E P → Dot X' E' P'
  | .v => .v
  | .o => .o
  | .anchor => .anchor
  | .name x => .name (ξ x)
  | .leaf e b => .leaf (ε e) b
  | .root j => .root (π j)

def toBar : Bar E L → Bar E' L'
  | .frame d => .frame d
  | .leaf e b => .leaf (ε e) b
  | .root l => .root (ζ l)

theorem toDot_inj : Function.Injective (toDot ξ ε π) := by
  intro x y h
  cases x <;> cases y <;> simp [toDot] at h ⊢ <;> exact h

theorem toBar_inj : Function.Injective (toBar ε ζ) := by
  intro x y h
  cases x <;> cases y <;> simp [toBar] at h ⊢ <;> exact h

end Turaudit.Catalog
