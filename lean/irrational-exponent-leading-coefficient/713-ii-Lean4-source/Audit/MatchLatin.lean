module

public import Audit.MatchRisk
public import Mathlib.Algebra.Group.Fin.Basic

/-! Use the existing common-neighbour and pruning lemmas with a cyclic Latin square as dummy ink. Only the uncoloured relation will be used here. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Matching
open Finset Pairing Transport
open scoped Classical
open Boards
variable {P V W : Type*} {K : ℕ} {U : P → Finset (Spell W)} {E : Finset P}
    {x y z a b : P} {S : Finset W} {w u v t : Spell W} {H L R : ℝ}
variable {B : ℝ}

variable [Fintype P]

def square (U : P → Finset (Spell W)) (E : Finset P) (L : ℝ) : Latin P :=
  let e := Fintype.equivFin P
  { left := E
    edge := edge U E L
    ink := fun x a => e.symm (e x + e a)
    hit := fun h => h.2.1
    row := fun _ _ h => e.injective (add_left_cancel (e.symm.injective h))
    col := fun _ _ h => e.injective (add_right_cancel (e.symm.injective h)) }

def near (U : P → Finset (Spell W)) (E : Finset P) (L : ℝ) (x : P) :=
  E.filter (edge U E L x)

theorem square_support (U : P → Finset (Spell W)) (E : Finset P) (L : ℝ) (x : P) :
    (square U E L).support x = near U E L x := rfl

theorem square_left (U : P → Finset (Spell W)) (E : Finset P) (L : ℝ) :
    (square U E L).left = E := rfl

end Turaudit.Matching
