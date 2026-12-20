module

public import Audit.FibreBox

/-! The exceptional coefficient locus is definable without a prior numerical fibre bound, and its thinness passes between algebraically closed fields. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Fibre
open Finset Freedom OrbitRows Slice
open scoped Classical
variable {k n m b : ℕ} {K L : Type} [Field K] [Field L] [IsAlgClosed K] [IsAlgClosed L]

def Bad (L : Finset (Fin k)) (q : Setup k n → K) (p : Coef k b m → K) :=
  ¬∀ c, {x | Box (works q p) L c x}.Finite

def badSet (n b m : ℕ) (L : Finset (Fin k)) : QE.Relation (Setup k n) (Coef k b m) :=
  fun _ _ _ q p => Bad L q p

theorem parametric (n b m : ℕ) (L : Finset (Fin k)) : QE.Parametric (badSet n b m L) := by
  intro R _ q p
  let P : QE.Family R (Fin k) := fun _ _ _ g c =>
    {x | Box (works (g ∘ q) (g ∘ p)) L c x}.Finite
  have h : QE.Definable P := fun S _ g c =>
    (box_parametric n b m L).finite S (Sum.elim (Sum.elim (g ∘ q) (g ∘ p)) c)
  exact h.every.not

theorem extend {I : Type} {P : QE.Form I} (h : QE.Uniform P) (f : K →+* L) (a : I → K) :
    P K a ↔ P L (f ∘ a) := by
  obtain ⟨s,hs⟩ := h.basic
  apply hs
  intro p _
  rw [←QE.value_natural,map_eq_zero_iff _ f.injective]

end Turaudit.Fibre
