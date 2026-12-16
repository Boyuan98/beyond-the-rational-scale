module

public import Audit.PickMenu

/-! A usable step has seven distinct roles. The centre v is outside these roles. The blocking condition is tested on the ordered triple of rows. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Pick
open Finset SimpleGraph Cubic Rect Steps High Pairing
open scoped Classical
variable {W : Type*} [Fintype W] {D : Board W W} {G : SimpleGraph W} {A : Finset (W × W)}
    {Γ : Finset (Square W)} {L : W → W → Finset (W × W)}
    {B g q K n : ℕ} {v i : W} {hn : R0.Legal n}
variable {u : Step W}

def move (u : Step W) : Low.Move W := ⟨Steps.row u,u.q.z,u.i⟩
def columns (u : Step W) : Tri W := (u.q.A,u.q.B,u.c)

def Safe (hn : R0.Legal n) (G : SimpleGraph W) (K : ℕ) (u : Step W) :=
  distinct (triple u) ∧ distinct (columns u) ∧
    ¬Glue.Available (Glue.small hn) G K (vec (triple u)) ∧
    ¬touches (block hn G K (triple u)) (columns u)

omit [Fintype W] in
theorem lookup (u : Step W) (a : Option Bool) :
    point u a = Rich.atRole (columns u) a := by rcases a with _|(_|_) <;> rfl

omit [Fintype W] in
theorem lookup_row (u : Step W) (a : Option Bool) :
    Low.point (move u) a = segment u a ∧ segment u a = Rich.atRole (triple u) a := by
  rcases a with _|(_|_) <;> exact ⟨rfl,rfl⟩

theorem injective (h : Menus D Γ L B g A q) (hg : Inside G (tableOf D))
    (ha : Action L u) (hs : Safe hn G K u) :
    Function.Injective (Low.assign (point u) (move u)) := by
  have hx : Function.Injective (Low.point (move u)) := by
    intro a b he
    rw [(lookup_row u a).1,(lookup_row u b).1,(lookup_row u a).2,(lookup_row u b).2] at he
    exact Rich.roles_inj hs.1 he
  have hy : Function.Injective (point u) := by
    intro a b he
    rw [lookup,lookup] at he
    exact Rich.roles_inj hs.2.1 he
  have hi (a : Option Bool) : point u a ≠ u.i := (h.distinct _ _ _ _ (ha a)).1
  have hz : Function.Injective (Low.column (point u) (move u)) := by
    rintro (_|a) (_|b) he
    · rfl
    · exact False.elim (hi b he.symm)
    · exact False.elim (hi a he)
    · exact congrArg some (hy he)
  apply Wire.sum_inj hx hz
  rintro a b he
  have hr : Low.point (move u) a ∈ Rect.rows (tableOf D) := by
    rw [(lookup_row u a).1]
    exact Rect.row _ (on_short _ (h.table.line _ _ _ _ (ha a))).1
  have hc : Low.column (point u) (move u) b ∈ Rect.rows (rev (tableOf D)) := by
    cases b with
    | none => exact Rect.col _ (h.table.witness _ _ _ _ (ha none))
    | some j => exact Rect.col _ (h.table.point _ _ _ _ (ha j))
  rw [he] at hr
  exact Finset.disjoint_left.mp hg.apart hr hc

end Turaudit.Pick
