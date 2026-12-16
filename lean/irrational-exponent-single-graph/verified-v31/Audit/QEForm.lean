module

public import Audit.QEBlock
public import Mathlib.Algebra.MvPolynomial.Equiv

/-! A uniform formula has one finite certificate of integer-polynomial zero tests, simultaneously over all algebraically closed fields. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.QE
open Finset MvPolynomial
open scoped Classical
variable {I R S K : Type} [CommRing R] [CommRing S] [Field K]

abbrev Form (I : Type) :=
  ∀ (K : Type) [Field K] [IsAlgClosed K], (I → K) → Prop

def Uniform (P : Form I) :=
  ∀ (R : Type) [CommRing R] (a : I → R),
    Visible (fun w : Env R => P w.K (w.φ ∘ a))

def value (a : I → R) : MvPolynomial I ℤ →+* R :=
  eval₂Hom (Int.castRingHom R) a

theorem value_X (a : I → R) (i : I) : value a (X i)=a i :=
  eval₂Hom_X' _ _ _

theorem value_C (a : I → R) (z : ℤ) : value a (MvPolynomial.C z)=↑z :=
  eval₂Hom_C _ _ _

theorem value_natural (f : R →+* S) (a : I → R) (p : MvPolynomial I ℤ) :
    f (value a p) = value (f ∘ a) p := by
  induction p using MvPolynomial.induction_on with
  | C z => rw [value_C,value_C,map_intCast]
  | add p q hp hq => rw [map_add,map_add,map_add,hp,hq]
  | mul_X p i hp => rw [map_mul,map_mul,map_mul,hp,value_X,value_X];rfl

def atPoint [IsAlgClosed K] (a : I → K) : Env (MvPolynomial I ℤ) :=
  ⟨K,value a⟩

theorem Uniform.tests {P : Form I} (h : Uniform P) :
    ∃ s : Finset (MvPolynomial I ℤ), ∀ (x y : Env (MvPolynomial I ℤ)), Agrees s x y →
      (P x.K (x.φ ∘ X) ↔ P y.K (y.φ ∘ X)) :=
  h (MvPolynomial I ℤ) X

theorem Uniform.basic {P : Form I} (h : Uniform P) :
    ∃ s : Finset (MvPolynomial I ℤ),
      ∀ (K L : Type) [Field K] [IsAlgClosed K] [Field L] [IsAlgClosed L]
        (a : I → K) (b : I → L),
        (∀ p ∈ s, value a p=0 ↔ value b p=0) → (P K a ↔ P L b) := by
  obtain ⟨s,hs⟩ := h.tests
  refine ⟨s,?_⟩
  intro K L _ _ _ _ a b he
  have ht := hs (atPoint a) (atPoint b) he
  change P K (value a ∘ X) ↔ P L (value b ∘ X) at ht
  rwa [show value a ∘ X=a from funext (value_X a),
    show value b ∘ X=b from funext (value_X b)] at ht

end Turaudit.QE
