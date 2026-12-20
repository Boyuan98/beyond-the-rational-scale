module

public import Audit.VectorRel
public import Mathlib.LinearAlgebra.Dual.Lemmas

/-! The transpose is taken with respect to the ordinary bilinear dot product. This convention is also used in the opposite orientation. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Vectors
open Finset PG Module Matrix
open scoped Classical
variable {K : Type} [Field K] {a b c d : Vec K}

def toForm (K : Type) [Field K] : Vec K ≃ₗ[K] Dual K (Vec K) := by
  let f : Vec K →ₗ[K] Dual K (Vec K) := dotProductBilin K K
  have h : Function.Injective f := fun a b h => dotProduct_eq _ _ (fun v => DFunLike.congr_fun h v)
  exact LinearEquiv.ofBijective f ⟨h,
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (Subspace.dual_finrank_eq (K:=K) (V:=Vec K)).symm).mp h⟩

theorem toForm_apply (a b : Vec K) : toForm K a b=a ⬝ᵥ b := rfl

variable {V : Type} [AddCommGroup V] [Module K V]

def covector (U : V ≃ₗ[K] Vec K) : Dual K V ≃ₗ[K] Vec K :=
  U.symm.dualMap.trans (toForm K).symm

theorem covector_eval (U : V ≃ₗ[K] Vec K) (l : Dual K V) (v : V) :
    covector U l ⬝ᵥ U v=l v := by
  rw [←toForm_apply,covector,LinearEquiv.trans_apply,LinearEquiv.apply_symm_apply]
  change l (U.symm (U v))=_
  rw [LinearEquiv.symm_apply_apply]

variable [FiniteDimensional K V]

def reverse (U : Dual K V ≃ₗ[K] Vec K) : V ≃ₗ[K] Vec K :=
  (evalEquiv K V).trans (covector U)

theorem reverse_eval (U : Dual K V ≃ₗ[K] Vec K) (l : Dual K V) (v : V) :
    reverse U v ⬝ᵥ U l=l v :=
  covector_eval U (Dual.eval K V v) l

theorem reverse_covector (U : Dual K V ≃ₗ[K] Vec K) (l : Dual K V) :
    covector (reverse U) l=U l := by
  apply dotProduct_eq
  intro u
  obtain ⟨v,rfl⟩ := (reverse U).surjective u
  rw [covector_eval,dotProduct_comm,reverse_eval]

end Turaudit.Vectors
