module

public import Audit.Factorial
public import Mathlib.FieldTheory.Finite.Extension
public import Mathlib.FieldTheory.PrimitiveElement

/-! One finite splitting field and one monic presentation, chosen
before the assignment or the list element. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Select
open Polynomial Module
open scoped Classical

theorem common_splitting (R : Type*) [Field R] [Fintype R]
    (p : ℕ) [Fact p.Prime] [CharP R p] (d : ℕ) :
    ∃ (E : Type) (_ : Field E) (_ : Fintype E) (_ : Algebra R E) (g : PowerBasis R E),
      finrank R E = d.factorial ∧ (minpoly R g.gen).Monic ∧
      Irreducible (minpoly R g.gen) ∧ (minpoly R g.gen).natDegree = d.factorial ∧
      ∀ f : R[X], f.natDegree ≤ d → (f.map (algebraMap R E)).Splits := by
  let : NeZero (d.factorial) := ⟨(Nat.factorial_pos d).ne'⟩
  let E := FiniteField.Extension R p d.factorial
  let : Fintype E := Fintype.ofFinite E
  have hE := FiniteField.finrank_extension R p d.factorial
  let g := Field.powerBasisOfFiniteOfSeparable R E
  have hI : IsIntegral R g.gen := IsIntegral.of_finite R _
  exact ⟨E,inferInstance,inferInstance,inferInstance,g,hE,minpoly.monic hI,
    minpoly.irreducible hI,g.natDegree_minpoly.trans (g.finrank.symm.trans hE),
    fun _ hf => factorial_split hE hf⟩

end Turaudit.Select
