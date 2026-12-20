module

public import Audit.CatalogFamily

/-! Embed one local incidence pattern into the active part of the full selector pattern. Old names never map to the extra variable. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Catalog
open SimpleGraph Finset PG Module Selector
open scoped Classical
variable {A X E P L : Type} {n m : ℕ}
variable {u : Script A X E P L} {M : Model} {C : Set Model}
variable (F : Sheet n m) (i : Fin n)

abbrev Dots (t : Test m) := Dot (Xs t) (Es t) (Ps t)
abbrev Bars (t : Test m) := Bar (Es t) (Ls t)

def dots : Dots (F i) → Wire.Point n (Claims F) (Names F) (Leaves F) (Points F)
  | .v => .inl .v
  | .o => .inl .o
  | .anchor => .inl .anchor
  | .name x => .inl (.right (.inl (.var (name F i x))))
  | .leaf e b => .inl (.leaf (leaf F i e) b)
  | .root j => .inr (point F i j)

def bars : Bars (F i) → Wire.Line n (Claims F) (Names F) (Leaves F) (Lines F)
  | .frame a => .inl a
  | .leaf e b => .inr (.inl (.leaf (leaf F i e) b))
  | .root l => .inr (.inr (line F i l))

theorem dots_inj : Function.Injective (dots F i) := by
  intro x y h
  cases x <;> cases y <;> simp [dots,name,leaf,point] at h ⊢ <;> exact h

theorem bars_inj : Function.Injective (bars F i) := by
  intro x y h
  cases x <;> cases y <;> simp [bars,leaf,line] at h ⊢ <;> exact h

theorem dot_kept (x : Dots (F i)) : dots F i x∈Wire.keepPt (family F) i := by
  cases x <;> simp [Wire.keepPt,dots,name,leaf,point,family]

theorem bar_kept (l : Bars (F i)) : bars F i l∈Wire.keepLn (family F) i := by
  cases l <;> simp [Wire.keepLn,bars,leaf,line,family]

theorem frame_kept {x : Dots (F i)} {f : Wire.Frame} (h : fromFrame x f) :
    Wire.incidence (claims F) (trees F) (dots F i x) (bars F i (.frame f)) := by
  cases x <;> cases f <;> simp [Wire.incidence,Wire.takes,Wire.mainFrame,dots,bars,fromFrame] at h ⊢
  all_goals first | exact h | exact Eq.symm h

end Turaudit.Catalog
