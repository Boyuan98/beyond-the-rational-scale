module

public import Audit.PerturbConjugate
public import Mathlib.Dynamics.PeriodicPts.Defs

/-! In prime period, any nonfixed point provides the full number of distinct conjugates. The construction uses no choice of a primitive field element. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Perturb
open Finset Matrix Fibre Slice OrbitRows
open scoped Classical
open Function
variable {k : ℕ} {K : Type} [Field K] {τ : K ≃+* K}

theorem iterate_eq (x : K) (n : ℕ) : (τ^n) x=τ^[n] x := by simp

theorem distinct (hk : k.Prime) (ho : τ^k=1) {x : K} (hx : τ x≠x) :
    Function.Injective (conjugate k τ x) := by
  have ht : IsPeriodicPt τ k x := by
    change τ^[k] x=x
    rw [←iterate_eq,ho]
    rfl
  have he : minimalPeriod τ x=k :=
    ((Nat.dvd_prime hk).mp ht.minimalPeriod_dvd).resolve_left
      fun h => hx (minimalPeriod_eq_one_iff_isFixedPt.mp h)
  intro i j h
  rw [conjugate,conjugate,iterate_eq,iterate_eq] at h
  exact Fin.ext ((iterate_eq_iterate_iff_of_lt_minimalPeriod
    (he.symm ▸ i.isLt) (he.symm ▸ j.isLt)).mp h)

end Turaudit.Perturb
