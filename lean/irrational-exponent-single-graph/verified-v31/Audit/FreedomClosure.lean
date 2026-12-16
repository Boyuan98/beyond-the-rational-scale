module

public import Audit.QETransport
public import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
public import Mathlib.RingTheory.AlgebraicIndependent.AlgebraicClosure
public import Mathlib.FieldTheory.AlgebraicClosure
public import Mathlib.Combinatorics.Matroid.Rank.ENat

/-! Algebraic dependence is the closure operator of the algebraic matroid. The closure in an algebraically closed field is itself an algebraically closed field. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Freedom
open Finset
open scoped Classical
variable (F : Type) {K : Type} [Field F] [Field K] [Algebra F K]

def cl (s : Set K) : IntermediateField F K :=
  (algebraicClosure (IntermediateField.adjoin F s) K).restrictScalars F

theorem mem_cl {s : Set K} {x : K} :
    x∈cl F s ↔ IsAlgebraic (Algebra.adjoin F s) x := by
  rw [cl,IntermediateField.mem_restrictScalars,mem_algebraicClosure_iff]
  exact IntermediateField.isAlgebraic_adjoin_iff

theorem closure (s : Set K) :
    (cl F s : Set K)=(AlgebraicIndependent.matroid F K).closure s := by
  rw [AlgebraicIndependent.matroid_closure_eq]
  exact Set.ext fun x => mem_cl F

theorem contained (s : Set K) : s ⊆ cl F s :=
  (IntermediateField.adjoin_le_iff.mp
    (show IntermediateField.adjoin F s ≤ cl F s from fun x hx =>
      (mem_cl F).mpr (IntermediateField.isAlgebraic_adjoin_iff.mp
        (isAlgebraic_algebraMap (⟨x,hx⟩ : IntermediateField.adjoin F s)))))

theorem closed [IsAlgClosed K] (s : Set K) : IsAlgClosed (cl F s) :=
  IsAlgClosure.isAlgClosed (IntermediateField.adjoin F s)
    (K:=algebraicClosure (IntermediateField.adjoin F s) K)

variable {F} {s t : Set K}

theorem cl_mono (h : s⊆t) : cl F s ≤ cl F t := by
  change (cl F s : Set K) ⊆ (cl F t : Set K)
  rw [closure,closure]
  exact Matroid.closure_mono _ h

theorem absorb (h : s⊆cl F t) : cl F s ≤ cl F t := by
  change (cl F s : Set K) ⊆ (cl F t : Set K)
  rw [closure,closure]
  exact Matroid.closure_subset_closure_of_subset_closure (by rwa [←closure])

end Turaudit.Freedom
