module

public import Audit.PolyName

/-! Bounded lists of scalar polynomials. No global choice from a disjunction is made for any of the elements of the recovered field. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.PolyName
open Finset Polynomial Local
open scoped Classical
variable {Ω : Type*} {Γ : Set (Ω → Prop)} {u v b d : ℕ}
    {R : Type} [Field R] {K : Ω → Type} [∀ ω, Field (K ω)]
    {θ : ∀ ω, R → K ω} {σ : ∀ ω, K ω ≃+* K ω}

def Root {K' : Type} [Field K'] (θ : R → K') (x : K') (S : Finset R[X]) :=
  ∃ p∈S, (via θ p).eval x=0

structure Lists (Γ : Set (Ω → Prop)) (θ : ∀ ω, R → K ω)
    (σ : ∀ ω, K ω ≃+* K ω) (d u : ℕ) (ps : R → Finset R[X]) : Prop where
  bounded : ∀ y, (ps y).card≤d
  nz : ∀ y, ∀ p∈ps y, p≠0
  degree : ∀ y, ∀ p∈ps y, p.natDegree≤d
  vanishes : ∀ y, Witness Γ u (fun ω => Root (θ ω) (σ ω (θ ω y)) (ps y))

end Turaudit.PolyName
