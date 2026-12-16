module

public import Audit.QEFiniteTuple

/-! Uniform sizes for individual coordinate images in all finite specializations of a formula with finitely many free parameters. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.QE
open Finset Polynomial
open scoped Classical
variable {A I : Type} [Finite I] {Q : Relation A I}

theorem Parametric.card (h : Parametric Q) (i : I) :
    ∃ D, ∀ (K : Type) [Field K] [IsAlgClosed K] (a : A → K),
      {x | Q K a x}.Finite → ∃ T : Finset K, T.card≤D ∧ ∀ x, Q K a x → x i∈T := by
  let vars : A → MvPolynomial A ℤ := MvPolynomial.X
  obtain ⟨D,hd⟩ := (h.coordinate i vars).bound
  refine ⟨D,?_⟩
  intro K _ _ a hf
  let w := atPoint a
  have he : w.φ ∘ vars=a := funext (value_X a)
  have ho (x : K) : QE.coordinate Q i vars (w.adjoin x) ↔ output Q i K a x := by
    have hh := over Q i vars w x
    rw [he] at hh
    exact hh
  have ht : finiteAt (QE.coordinate Q i vars) w :=
    ((finite_tuple Q _).mp hf i).subset fun z hz => (ho z).mp hz
  obtain ⟨T,hT,hh⟩ := hd w ht
  exact ⟨T,hT,fun x hx => hh _ ((ho _).mpr ⟨x,hx,rfl⟩)⟩

end Turaudit.QE
