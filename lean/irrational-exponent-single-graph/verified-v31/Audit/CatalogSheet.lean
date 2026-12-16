module

public import Audit.CatalogList

/-! Form a disjoint typed collection of all the old tests. None is reserved for the extra variable or the tautological assertion. Roots and leaf labels retain their test owner. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Catalog
open SimpleGraph Finset PG Module Selector
open scoped Classical
variable {A X E P L : Type} {n m : ℕ}
variable {u : Script A X E P L} {M : Model} {C : Set Model}
variable {F : Sheet n m} {i : Fin n}

abbrev Claims (F : Sheet n m) := Σ i : Fin n, Option (As (F i))
abbrev Names (F : Sheet n m) := Σ i : Fin n, Option (Xs (F i))
abbrev Leaves (F : Sheet n m) := Σ i : Fin n, Es (F i)
abbrev Points (F : Sheet n m) := Σ i : Fin n, Ps (F i)
abbrev Lines (F : Sheet n m) := Σ i : Fin n, Ls (F i)

def claims (F : Sheet n m) : Specs n (Claims F) (Names F) where
  test a := a.1
  kind a := a.2.elim false (F a.1).2.kind
  arg a j := ⟨a.1,a.2.map (fun b => (F a.1).2.arg b j)⟩

def trees (F : Sheet n m) : Wire.Forest (Names F) (Leaves F) (Points F) (Lines F) where
  first e := ⟨e.1,some ((F e.1).2.tree.first e.2)⟩
  second e := ⟨e.1,some ((F e.1).2.tree.second e.2)⟩
  root e := ((F e.1).2.tree.root e.2).map (fun j => ⟨e.1,j⟩)
  parent p := ((F p.1).2.tree.parent p.2).map (fun j => ⟨p.1,j⟩)

def name (F : Sheet n m) (i : Fin n) (x : Xs (F i)) : Names F := ⟨i,some x⟩
def leaf (F : Sheet n m) (i : Fin n) (e : Es (F i)) : Leaves F := ⟨i,e⟩
def point (F : Sheet n m) (i : Fin n) (j : Ps (F i)) : Points F := ⟨i,j⟩
def line (F : Sheet n m) (i : Fin n) (l : Ls (F i)) : Lines F := ⟨i,l⟩

theorem name_inj (F : Sheet n m) (i : Fin n) : Function.Injective (name F i) := by
  intro x y h
  simpa [name] using h

theorem leaf_inj (F : Sheet n m) (i : Fin n) : Function.Injective (leaf F i) := by
  intro x y h
  simpa [leaf] using h

theorem point_inj (F : Sheet n m) (i : Fin n) : Function.Injective (point F i) := by
  intro x y h
  simpa [point] using h

theorem line_inj (F : Sheet n m) (i : Fin n) : Function.Injective (line F i) := by
  intro x y h
  simpa [line] using h

theorem attach {I : Type} {Y : I → Type} {i : I} {s : Option (Y i)} {z : Σ j, Y j}
    (h : s.map (Sigma.mk i)=some z) : ∃ x, s=some x ∧ Sigma.mk i x=z := by
  cases s with
  | none => cases h
  | some x => exact ⟨x,rfl,Option.some.inj h⟩

theorem slot_at (F : Sheet n m) (i : Fin n) (e : Es (F i)) (b : Bool) :
    ForestFill.slot (trees F) (leaf F i e,b)=name F i (ForestFill.slot (F i).2.tree (e,b)) := by
  cases b <;> rfl

end Turaudit.Catalog
