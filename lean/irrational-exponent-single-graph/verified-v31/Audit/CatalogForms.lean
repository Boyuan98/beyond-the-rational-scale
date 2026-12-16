module

public import Audit.GeoPlane

/-! A test before the extra assertion is attached. Assertions may repeat names. All two-slot leaf names are distinct, roots have children, and all three kinds of tree are allowed. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Catalog
open SimpleGraph Finset PG Module Selector
open scoped Classical
variable {A X E P L : Type} {n m : ℕ}

structure Script (A X E P L : Type) where
  kind : A → Bool
  arg : A → Fin 4 → X
  tree : Wire.Forest X E P L
  apart : Function.Injective (ForestFill.slot tree)
  rooted : Wire.Rooted tree

variable [Fintype A] [Fintype X] [Fintype E] [Fintype P] [Fintype L]

def shape (u : Script A X E P L) :
    (A → Bool) × (A → Fin 4 → X) × (E → X) × (E → X) × (E → Option P) × (P → Option L) :=
  (u.kind,u.arg,u.tree.first,u.tree.second,u.tree.root,u.tree.parent)

omit [Fintype A] [Fintype X] [Fintype E] [Fintype P] [Fintype L] in
theorem shape_inj : Function.Injective (shape (A:=A) (X:=X) (E:=E) (P:=P) (L:=L)) := by
  rintro ⟨k,a,⟨f,s,r,p⟩,_,_⟩ ⟨k',a',⟨f',s',r',p'⟩,_,_⟩ he
  simp only [shape,Prod.mk.injEq] at he
  obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩ := he
  rfl

instance : Fintype (Script A X E P L) := by
  have : Finite (Script A X E P L) := Finite.of_injective _ shape_inj
  exact Fintype.ofFinite _

structure Arity (m : ℕ) where
  assertions : Fin (m+1)
  names : Fin (m+1)
  leaves : Fin (m+1)
  points : Fin (m+1)
  lines : Fin (m+1)
  deriving Fintype

abbrev Form (a : Arity m) := Script (Fin a.assertions.val) (Fin a.names.val)
  (Fin a.leaves.val) (Fin a.points.val) (Fin a.lines.val)

abbrev Test (m : ℕ) := Σ a : Arity m, Form a

abbrev As (t : Test m) := Fin t.1.assertions.val
abbrev Xs (t : Test m) := Fin t.1.names.val
abbrev Es (t : Test m) := Fin t.1.leaves.val
abbrev Ps (t : Test m) := Fin t.1.points.val
abbrev Ls (t : Test m) := Fin t.1.lines.val

def within (_u : Script A X E P L) (m : ℕ) :=
  Fintype.card A ≤ m ∧ Fintype.card X ≤ m ∧ Fintype.card E ≤ m ∧
  Fintype.card P ≤ m ∧ Fintype.card L ≤ m

end Turaudit.Catalog
