module

public import Audit.OuterBound
public import Audit.PlaneHomogeneous
public import Audit.VectorCost

/-! Column form of a common projective change of frame. U points from model coordinates back to named coordinates. Pulling back a covector therefore uses U transposed. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Project
open Finset Module PlaneModel Vectors Matrix Local
open scoped Classical
variable {R K : Type} [Field R] [Field K]

def basis (K : Type) [Field K] (i : Fin 3) : Vec K := Pi.single i 1

theorem unit_dot (x : Vec K) (i : Fin 3) : x ⬝ᵥ basis K i = x i := by
  exact dotProduct_single_one x i

def adjoint (U : Vec K ≃ₗ[K] Vec K) : Vec K ≃ₗ[K] Vec K :=
  ((toForm K).trans U.dualMap).trans (toForm K).symm

theorem adjoint_dot (U : Vec K ≃ₗ[K] Vec K) (x y : Vec K) :
    adjoint U x ⬝ᵥ y=x ⬝ᵥ U y := by
  rw [←toForm_apply,adjoint,LinearEquiv.trans_apply,LinearEquiv.apply_symm_apply]
  rfl

theorem component (U : Vec K ≃ₗ[K] Vec K) (x : Vec K) (i : Fin 3) :
    adjoint U x i=x ⬝ᵥ U (basis K i) := by
  rw [←adjoint_dot,unit_dot]

theorem undo (U : Vec K ≃ₗ[K] Vec K) (x : Vec K) :
    adjoint U (covector U (toForm K x))=x := by
  apply dotProduct_eq
  intro y
  rw [adjoint_dot,covector_eval,toForm_apply]

def Match (φ : R → K) (V : Vec R ≃ₗ[R] Vec R) (U : Vec K ≃ₗ[K] Vec K) :=
  ∃ c : K, c≠0 ∧ ∀ i, U (basis K i)=c • via φ (V (basis R i))

theorem faithful {J : Type} {j : J → Vec K} (hj : Faithful j)
    (U : Vec K ≃ₗ[K] Vec K) : Faithful (adjoint U ∘ j) := by
  constructor
  · intro i
    exact (map_ne_zero_iff _ (adjoint U).injective).mpr (hj.1 i)
  rintro i l ⟨s,_,he⟩
  exact hj.smul i l s ((adjoint U).injective (by rw [map_smul];exact he))

end Turaudit.Project
