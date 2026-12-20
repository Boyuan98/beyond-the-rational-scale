module

public import Audit.EliminateNamed
public import Audit.PolyLists

/-! Vector equations indexed by the input. Their coefficients use v common parameters. They impose no independence assumption on these parameters. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Eliminate
open Finset Matrix
open scoped Classical
open Polynomial Local
variable {R K : Type} [Field R] [Field K] {v r n : ℕ}

abbrev Table (v r n : ℕ) (R : Type) := R → Fin n → Fin r → Row v R

def Test (A : Table v r n R) (B : Row v K) (φ : R → K) (x : K) (y : R) :=
  ∃ l : Fin n,
    (∑ a : Fin r, x^a.val • (φ ∘ A y l a)) ⬝ᵥ B=0 ∧
    ∃ a : Fin r, (φ ∘ A y l a) ⬝ᵥ B≠0

abbrev Choices (v n : ℕ) := (Fin v → Fin n) × Tag v

variable (A : Table v r n R) (y : R)

def rows (d : Fin v → Fin n) : Rows v r R := fun i => A (y^power r i) (d i)

variable [NeZero r]

def candidate (c : Choices v n) := polynomial (augmented c.2 (rows A y c.1))

def list := (univ.image (candidate A y)).erase 0

def length (v r n : ℕ) := max (Fintype.card (Choices v n)) ((r+1)^v)

theorem small_list : (list A y).card≤length v r n := by
  unfold list
  exact card_erase_le.trans (card_image_le.trans (by rw [card_univ];exact le_max_left _ _))

theorem nonzero {p : R[X]} (h : p∈list A y) : p≠0 := (mem_erase.mp h).1

theorem small_degree {p : R[X]} (h : p∈list A y) : p.natDegree≤length v r n := by
  obtain ⟨c,_,rfl⟩ := mem_image.mp (mem_erase.mp h).2
  exact (degree _).trans (le_max_right _ _)

end Turaudit.Eliminate
