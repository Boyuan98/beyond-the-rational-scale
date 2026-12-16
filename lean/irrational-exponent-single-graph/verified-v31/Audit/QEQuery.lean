module

public import Audit.QEFinite
public import Audit.QETransport

/-! A bound on output equations is fixed before the fields, shared parameters and per-input parameters. Finiteness always refers to the algebraic closure. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.QE
open Finset Polynomial
open scoped Classical
variable {I J K : Type} [Field K]

abbrev Query (I J : Type) :=
  ∀ (K : Type) [Field K] [IsAlgClosed K], (I → K) → (J → K) → K → Prop

def Regular (P : Query I J) :=
  ∀ (R : Type) [CommRing R] (b : I → R) (a : J → R) (x : R),
    Visible (fun w : Env R => P w.K (w.φ ∘ b) (w.φ ∘ a) (w.φ x))

abbrev up (K : Type) [Field K] := algebraMap K (AlgebraicClosure K)

def Realized (P : Query I J) (b : I → K) (a : J → K) (x : K) :=
  let F := P (AlgebraicClosure K) (up K ∘ b) (up K ∘ a)
  {z | F z}.Finite ∧ F (up K x)

abbrev Coeffs (I J : Type) := MvPolynomial I (MvPolynomial J ℤ)

def shared (J : Type) (i : I) : Coeffs I J := MvPolynomial.X i

def named (I : Type) (j : J) : Coeffs I J := MvPolynomial.C (MvPolynomial.X j)

def read (b : I → K) (a : J → K) : Coeffs I J →+* K :=
  MvPolynomial.eval₂Hom (value a) b

def genericQuery (P : Query I J) (w : Env (Coeffs I J)[X]) :=
  P w.K (w.φ ∘ Polynomial.C ∘ shared J) (w.φ ∘ Polynomial.C ∘ named I) (w.φ X)

abbrev session (b : I → K) (a : J → K) : Env (Coeffs I J) :=
  ⟨AlgebraicClosure K,(up K).comp (read b a)⟩

theorem at_query (P : Query I J) (b : I → K) (a : J → K) (x : AlgebraicClosure K) :
    genericQuery P ((session b a).adjoin x) ↔
    P (AlgebraicClosure K) (up K ∘ b) (up K ∘ a) x := by
  have he : ∀ z, ((session b a).adjoin x).φ (Polynomial.C z) = up K (read b a z) := by
    intro z
    rw [Env.adjoin_eq,map_C,eval_C]
    rfl
  have hx : ((session b a).adjoin x).φ X=x := by
    rw [Env.adjoin_eq,map_X,eval_X]
  unfold genericQuery
  rw [show ((session b a).adjoin x).φ ∘ Polynomial.C ∘ shared J=up K ∘ b from
    funext fun i => by simp only [Function.comp_apply,he,read,shared,MvPolynomial.eval₂Hom_X']; rfl,
    show ((session b a).adjoin x).φ ∘ Polynomial.C ∘ named I=up K ∘ a from
    funext fun j => by simp only [Function.comp_apply,he,read,named,MvPolynomial.eval₂Hom_C,value_X]; rfl,hx]
  exact Iff.rfl

end Turaudit.QE
