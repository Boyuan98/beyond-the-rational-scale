module

public import Audit.LocalDeterminant
public import Mathlib.Algebra.Polynomial.BigOperators

/-! A named polynomial uses a function on coefficients, without any ring homomorphism assumption. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.PolyName
open Finset Polynomial Local
open scoped Classical
variable {R K : Type} [Field R] [Field K] {θ : R → K}

def via (θ : R → K) (p : R[X]) : K[X] :=
  ∑ i∈p.support, monomial i (θ (p.coeff i))

theorem coeff (hz : θ 0=0) (p : R[X]) (i : ℕ) : (via θ p).coeff i=θ (p.coeff i) := by
  by_cases hi : p.coeff i=0
  · simp [via,coeff_monomial,Finsupp.single_apply,hi,hz]
  simp [via,coeff_monomial,Finsupp.single_apply,hi]

theorem dim (θ : R → K) (p : R[X]) : (via θ p).natDegree≤p.natDegree := by
  unfold via
  apply natDegree_sum_le_of_forall_le
  exact fun i hi => (natDegree_monomial_le _).trans (le_natDegree_of_mem_supp _ hi)

theorem self (p : R[X]) : via id p=p := by
  ext i
  exact coeff rfl p i

theorem change {L : Type} [Field L] (φ : K → L) (hφ : φ 0=0) (hθ : θ 0=0) (p : R[X]) :
    via φ (via θ p)=via (φ ∘ θ) p := by
  ext i
  rw [coeff hφ,coeff hθ,coeff (show (φ ∘ θ) 0=0 from by simp [hθ,hφ])]
  rfl

theorem hom (f : R →+* K) (p : R[X]) : via f p=p.map f := by
  ext i
  rw [coeff (map_zero f),coeff_map]

end Turaudit.PolyName
