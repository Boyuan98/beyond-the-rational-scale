module

public import Audit.ProjectiveDecision

/-! Matrix conventions for the inverse change of frame and passage from an ordinary nonsingular matrix to a linear equivalence. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Projective
open Finset Matrix Vectors PlaneModel Separation
open scoped Classical
variable {k n m : ℕ} {R K : Type} [Field R] [Field K]
    {U : Vec K ≃ₗ[K] Vec K} {A B : Mat K}

def matrix (U : Vec K ≃ₗ[K] Vec K) : Mat K := LinearMap.toMatrix' U.toLinearMap

theorem matrix_apply (U : Vec K ≃ₗ[K] Vec K) (x : Vec K) : matrix U *ᵥ x=U x :=
  LinearMap.toMatrix'_mulVec U.toLinearMap x

theorem matrix_basis (U : Vec K ≃ₗ[K] Vec K) (i j : Fin 3) :
    matrix U i j=U (Project.basis K j) i :=
  LinearMap.toMatrix'_apply U.toLinearMap i j

theorem nonsingular (U : Vec K ≃ₗ[K] Vec K) : (matrix U).det≠0 := by
  apply isUnit_iff_ne_zero.mp
  rw [←isUnit_iff_isUnit_det,←mulVec_injective_iff_isUnit]
  intro x y h
  rw [matrix_apply,matrix_apply] at h
  exact U.injective h

theorem as_equiv (h : A.det≠0) : ∃ U : Vec K ≃ₗ[K] Vec K, matrix U=A := by
  let U := LinearEquiv.ofInjectiveEndo A.toLin' (inj h)
  refine ⟨U,?_⟩
  apply ext_of_mulVec_single
  intro i
  rw [matrix_apply]
  rfl

theorem cancel (U : Vec K ≃ₗ[K] Vec K) : matrix U*matrix U.symm=1 := by
  apply ext_of_mulVec_single
  intro i
  rw [←mulVec_mulVec,matrix_apply,matrix_apply,U.apply_symm_apply,one_mulVec]

theorem match_of_scalar {φ : R → K} (V : Vec R ≃ₗ[R] Vec R)
    (h : Scalar (matrix U.symm*(matrix V).map φ)) : Project.Match φ V U := by
  obtain ⟨d,hd,he⟩ := h
  have hh : (matrix V).map φ=d • matrix U := by
    have hl := congrArg (matrix U * ·) he
    rw [←Matrix.mul_assoc,cancel,Matrix.one_mul,Matrix.mul_smul,Matrix.mul_one] at hl
    exact hl
  refine ⟨d⁻¹,inv_ne_zero hd,?_⟩
  intro j
  funext i
  change U (Project.basis K j) i=d⁻¹*φ (V (Project.basis R j) i)
  rw [←matrix_basis,←matrix_basis]
  change matrix U i j=d⁻¹*((matrix V).map φ) i j
  rw [hh,Matrix.smul_apply,smul_eq_mul,inv_mul_cancel_left₀ hd]

end Turaudit.Projective
