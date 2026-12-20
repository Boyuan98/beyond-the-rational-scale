module

public import Audit.QEGeneral

/-! Finite-dimensional families with parameters in a ring. Thinness can be expressed again in the same language and admits a uniform degree bound. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.QE
open Finset MvPolynomial
open scoped Classical
variable {I R : Type} [CommRing R] {P : Family R I}

def variety (P : Family R I) (z : Env (MvPolynomial I R)) :=
  P z.K (z.φ.comp MvPolynomial.C) (z.φ ∘ X)

theorem variety_at (P : Family R I) (w : Env R) : atTuple (variety P) w = P w.K w.φ := by
  have hc (x : I → w.K) : ((w.tuple x).φ.comp MvPolynomial.C : R →+* w.K)=w.φ := by
    ext a
    exact eval₂Hom_C _ _ _
  funext x
  unfold atTuple variety
  rw [hc,show (w.tuple x).φ ∘ X=x from funext fun i => eval₂Hom_X' _ _ _]
  rfl

theorem Definable.thin (h : Definable P) : Visible (fun w : Env R => Thin (P w.K w.φ)) := by
  have hv : Visible (variety P) := h _ MvPolynomial.C X
  exact hv.thin.iff fun w => by rw [variety_at]

theorem Definable.bound (h : Definable P) :
    ∃ D, ∀ w : Env R, Thin (P w.K w.φ) → Bound D (P w.K w.φ) := by
  have hv : Visible (variety P) := h _ MvPolynomial.C X
  obtain ⟨D,hd⟩ := hv.bounds
  exact ⟨D,fun w => by simpa only [variety_at] using hd w⟩

theorem Definable.independent (h : Definable P) {K E : Type} [Field K] [IsAlgClosed K]
    [Field E] [Algebra E K] (f : R →+* K) (g : R →+* E) (hg : (algebraMap E K).comp g=f)
    (hd : ¬Thin (P K f)) (x : I → K) (hx : AlgebraicIndependent E x) : P K f x := by
  have hv : Visible (variety P) := h _ MvPolynomial.C X
  let w : Env R := ⟨K,f⟩
  have ht : ¬Thin (atTuple (variety P) w) := by rw [variety_at];exact hd
  have he : atTuple (variety P) w x := hv.independent w g hg ht x hx
  rw [variety_at] at he
  exact he

end Turaudit.QE
