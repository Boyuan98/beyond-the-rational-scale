module

public import Audit.FourFresh

/-! Rainbow paths with explicit middle and left indices. Their four colours are recorded in traversal order. -/
@[expose] public section
set_option autoImplicit false
set_option exponentiation.threshold 50000
noncomputable section
namespace Turaudit.Boards
open SimpleGraph Finset Pairing Low FinCount
open scoped Classical
variable {W : Type*} {U : Latin W} {V X Y : Finset W} {x y z a b : W} {d D r t : ℕ}

abbrev Route (W : Type*) := W × W × W

def Latin.roads (U : Latin W) (X : Finset W) (x y : W) :=
  (U.ways X x y).filter fun p => p.1≠x ∧ p.1≠y ∧ p.2.2 ∈ U.safe x y p.1 p.2.1

def Latin.word (U : Latin W) (x y : W) (p : Route W) : Fin 4 → W :=
  ![U.ink x p.2.1,U.ink p.1 p.2.1,U.ink p.1 p.2.2,U.ink y p.2.2]

structure Road (U : Latin W) (X : Finset W) (x y z a b : W) : Prop where
  mid : z ∈ X
  start : U.edge x a
  first : U.edge z a
  last : U.edge z b
  stop : U.edge y b
  diff : z≠x
  diff' : z≠y
  safe : b ∈ U.safe x y z a

theorem Latin.road : (z,a,b) ∈ U.roads X x y ↔ Road U X x y z a b := by
  rw [Latin.roads,mem_filter,Latin.way]
  exact ⟨fun ⟨⟨hz,⟨h₁,h₂⟩,h₄,h₃⟩,hx,hy,hb⟩ => ⟨hz,h₁,h₂,h₃,h₄,hx,hy,hb⟩,
    fun h => ⟨⟨h.mid,⟨h.start,h.first⟩,h.stop,h.last⟩,h.diff,h.diff',h.safe⟩⟩

theorem Road.left (h : Road U X x y z a b) : a≠b := Latin.different h.safe

theorem Road.rainbow (h : Road U X x y z a b) :
    Function.Injective (U.word x y (z,a,b)) := by
  have h₁ : U.ink x a ≠ U.ink z a := fun he => h.diff (U.col h.start h.first he).symm
  have h₂ : U.ink z b ≠ U.ink y b := fun he => h.diff' (U.col h.last h.stop he)
  have h₃ : U.ink x a ≠ U.ink z b := Latin.fresh h.safe false true
  have h₄ : U.ink x a ≠ U.ink y b := Latin.fresh h.safe false false
  have h₅ : U.ink z a ≠ U.ink z b := Latin.fresh h.safe true true
  have h₆ : U.ink z a ≠ U.ink y b := Latin.fresh h.safe true false
  intro i j he
  fin_cases i <;> fin_cases j <;> first | rfl | exact False.elim (by
    first | exact h₁ he | exact h₂ he | exact h₃ he | exact h₄ he | exact h₅ he | exact h₆ he
          | exact h₁ he.symm | exact h₂ he.symm | exact h₃ he.symm | exact h₄ he.symm
          | exact h₅ he.symm | exact h₆ he.symm)

end Turaudit.Boards
