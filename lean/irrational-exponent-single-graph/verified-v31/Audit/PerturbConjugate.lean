module

public import Audit.PerturbVandermonde

/-! The actual perturbations are computed in the ground field. After entrywise conjugation and passage to the algebraic closure they are exactly the translated Vandermonde grid. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Perturb
open Finset Matrix Fibre Slice OrbitRows
open scoped Classical
variable {k b m D : ℕ} {K L : Type} [Field K] [Field L]

abbrev Rows (b m : ℕ) (K : Type) := Fin b → Fin m → K

def tweak (p : Rows b m K) (ζ : K) (u : Attempt k b m D) : Rows b m K :=
  fun i l => p i l+Fibre.eval (fun j => ((u (i,j,l)).val:K)) ζ

def conjugate (k : ℕ) (τ : K ≃+* K) (ζ : K) (j : Fin k) := (τ^j.val) ζ

def stack (k : ℕ) (τ : K ≃+* K) (p : Rows b m K) (v : Coef k b m) :=
  (τ^v.2.1.val) (p v.1 v.2.2)

def named (f : K → L) (p : Rows b m K) : Rows b m L :=
  fun i l => f (p i l)

theorem stack_tweak (g : K →+* L) (τ : K ≃+* K) (p : Rows b m K) (ζ : K)
    (u : Attempt k b m D) :
    g ∘ stack k τ (tweak p ζ u) =
      g ∘ stack k τ p+transform b m (g ∘ conjugate k τ ζ) (fun i => ((u i).val:L)) := by
  funext v
  change g ((τ^v.2.1.val) (p v.1 v.2.2+Fibre.eval
    (fun j => ((u (v.1,j,v.2.2)).val:K)) ζ))=g ((τ^v.2.1.val) (p v.1 v.2.2))+
    Fibre.eval (fun j => ((u (v.1,j,v.2.2)).val:L)) (g ((τ^v.2.1.val) ζ))
  simp only [Fibre.eval,map_add,map_sum,map_mul,map_natCast,map_pow]

theorem run_conjugate (g : K →+* L) (τ : K ≃+* K) (p : Rows b m K) (x : K) (i : Fin b) :
    run (g ∘ stack k τ p) (g ∘ conjugate k τ x) i =
      g ∘ conjugate k τ (Fibre.eval (p i) x) := by
  funext j
  simp [conjugate,run,stack,Fibre.eval]

end Turaudit.Perturb
