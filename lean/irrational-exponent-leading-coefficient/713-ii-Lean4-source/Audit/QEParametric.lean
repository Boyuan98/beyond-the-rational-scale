module

public import Audit.QEVariety

/-! Parameter tuples with no coefficients other than integers. The density and degree statements are uniform over every choice of those parameters. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.QE
open Finset MvPolynomial
open scoped Classical
variable {I A R : Type} [CommRing R]

abbrev Relation (A I : Type) :=
  ∀ (K : Type) [Field K] [IsAlgClosed K], (A → K) → (I → K) → Prop

def Parametric (Q : Relation A I) :=
  ∀ (R : Type) [CommRing R] (a : A → R) (x : I → R),
    Visible (fun w : Env R => Q w.K (w.φ ∘ a) (w.φ ∘ x))

def assign (Q : Relation A I) (a : A → R) : Family R I :=
  fun K _ _ f x => Q K (f ∘ a) x

variable {Q : Relation A I} (h : Parametric Q)
include h

theorem Parametric.definable (a : A → R) : Definable (assign Q a) :=
  fun S _ f x => h S (f ∘ a) x

theorem Parametric.thin : Uniform (I:=A) (fun K _ _ a => Thin (Q K a)) :=
  fun _ _ a => (h.definable a).thin

theorem Parametric.bound :
    ∃ D, ∀ (K : Type) [Field K] [IsAlgClosed K] (a : A → K), Thin (Q K a) → Bound D (Q K a) := by
  obtain ⟨D,hd⟩ := (h.definable (X : A → MvPolynomial A ℤ)).bound
  refine ⟨D,?_⟩
  intro K _ _ a
  have ht := hd (atPoint a)
  change Thin (Q K (value a ∘ X)) → Bound D (Q K (value a ∘ X)) at ht
  rwa [show value a ∘ X=a from funext (value_X a)] at ht

theorem Parametric.independent {K E : Type} [Field K] [IsAlgClosed K] [Field E] [Algebra E K]
    (a : A → E) (hd : ¬Thin (Q K (algebraMap E K ∘ a)))
    (x : I → K) (hx : AlgebraicIndependent E x) :
    Q K (algebraMap E K ∘ a) x :=
  (h.definable a).independent (algebraMap E K) (RingHom.id E) rfl hd x hx

theorem Parametric.point {F K : Type} [Field F] [Field K] [Algebra F K] [IsAlgClosed K]
    {D : IntermediateField F K} (a : A → K) (ha : ∀ i, a i∈D)
    (hd : ¬Thin (Q K a)) (x : I → K) (hx : AlgebraicIndependent D x) : Q K a x :=
  h.independent (fun i => (⟨a i,ha i⟩ : D)) hd x hx

end Turaudit.QE
