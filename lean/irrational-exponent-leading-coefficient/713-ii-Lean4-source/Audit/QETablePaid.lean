module

public import Audit.QETable

/-! The cost of naming the auxiliary rows depends only on the finite menu. A different tuple of named parameters is permitted for each input. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.QE
open Finset Polynomial
open scoped Classical
open Local
universe u
variable {I J : Type}

def coeffSet (s : Menu I J) : Finset (MvPolynomial J ℤ) :=
  univ.image (fun t : Fin s.card × Fin (depth s) × Fin (terms s).card =>
    ((item s t.1).coeff t.2.1.val).coeff (item (terms s) t.2.2))

theorem table_paid (s : Menu I J) :
    ∃ d, ∀ {Ω : Type u} {Γ : Set (Ω → Prop)}
      {R : Type} [Field R] {K : Ω → Type} [∀ ω, Field (K ω)]
      {θ : ∀ ω, R → K ω}, Fields Γ θ → ∀ (a : R → J → R) (y : R),
      Witness Γ d (fun ω => ∀ l m, θ ω ∘ outputRows s a y l m=
        row (terms s) (θ ω ∘ a y) ((item s l).coeff m.val)) := by
  obtain ⟨d,hd⟩ := many.{u} (coeffSet s)
  refine ⟨d,?_⟩
  intro Ω Γ R _ K _ θ g a y
  apply (hd g (a y)).map
  intro ω h l m
  funext i
  exact h (((item s l).coeff m.val).coeff (item (terms s) i))
    (mem_image.mpr ⟨(l,m,i),mem_univ _,rfl⟩)

end Turaudit.QE
