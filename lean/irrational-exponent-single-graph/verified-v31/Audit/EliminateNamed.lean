module

public import Audit.EliminatePolynomial
public import Audit.PolyName

/-! An array is named entry by entry. The same tuple of digits indexes the polynomial coefficients on the two sides. No injectivity of the naming function is used. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Eliminate
open Finset Matrix
open scoped Classical
open Polynomial
variable {R K : Type} [Field R] [Field K] {v r : ℕ} {φ : R → K}

def named (φ : R → K) (A : Rows v r R) : Rows v r K :=
  fun i a j => φ (A i a j)

omit [Field R] [Field K] in
theorem named_choice (φ : R → K) (A : Rows v r R) (t : Pick v r) :
    atChoice (named φ A) t=(atChoice A t).map φ := rfl

theorem named_padding [NeZero r] (hz : φ 0=0) (ho : φ 1=1)
    (A : Rows v r R) (t : Tag v) :
    named φ (augmented t A)=augmented t (named φ A) := by
  funext i a l
  cases he : t i with
  | none => simp [named,augmented,he]
  | some j =>
    by_cases ha : a=0
    · by_cases hl : l=j <;> simp [named,augmented,he,ha,hl,hz,ho]
    simp [named,augmented,he,ha,hz]

theorem off {i : ℕ} (hi : ¬∃ u : Pick v r, encode u=i) (A : Rows v r R) :
    (polynomial A).coeff i=0 := by
  have hn : ∀ u : Pick v r, encode u≠i := fun _ h => hi ⟨_,h⟩
  simp [polynomial,coeff_monomial,hn]

theorem named_poly (hz : φ 0=0) (A : Rows v r R)
    (h : ∀ t, φ (atChoice A t).det=((atChoice A t).map φ).det) :
    PolyName.via φ (polynomial A)=polynomial (named φ A) := by
  ext i
  rw [PolyName.coeff hz]
  by_cases hi : ∃ t : Pick v r, encode t=i
  · obtain ⟨t,rfl⟩ := hi
    rw [coefficient,coefficient,named_choice,h]
  rw [off hi,off hi,hz]

end Turaudit.Eliminate
