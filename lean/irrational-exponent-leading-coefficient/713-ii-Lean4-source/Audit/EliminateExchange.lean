module

public import Audit.LocalSums
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-! Exchange one non-annihilating row of an invertible matrix. This is the linear algebra behind the alternative elimination argument for §5.1. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Eliminate
open Finset Matrix
open scoped Classical
variable {K : Type} [Field K] {v : ℕ}

abbrev Row (v : ℕ) (K : Type) := Fin v → K

theorem exchange {M : Matrix (Fin v) (Fin v) K} (hm : M.det≠0)
    {B e : Row v K} (he : e ⬝ᵥ B≠0) :
    ∃ i, M i ⬝ᵥ B≠0 ∧ (M.updateRow i e).det≠0 := by
  let c := e ᵥ* M⁻¹
  have hx : c ᵥ* M=e := by
    rw [show c=e ᵥ* M⁻¹ from rfl,vecMul_vecMul,nonsing_inv_mul M (isUnit_iff_ne_zero.mpr hm),vecMul_one]
  have h : ∑ i, c i * (M i ⬝ᵥ B) ≠ 0 := by
    change c ⬝ᵥ M *ᵥ B≠0
    rw [dotProduct_mulVec,hx]
    exact he
  obtain ⟨i,_,hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  refine ⟨i,right_ne_zero_of_mul hi,?_⟩
  rw [←hx,vecMul_eq_sum,det_updateRow_sum]
  exact mul_ne_zero (left_ne_zero_of_mul hi) hm

theorem permute {M : Matrix (Fin v) (Fin v) K} (hm : M.det≠0)
    (s : Equiv.Perm (Fin v)) : (M.submatrix s id).det≠0 := by
  intro h
  have he := det_permute s.symm (M.submatrix s id)
  have h₁ : (M.submatrix s id).submatrix s.symm id=M := by
    ext i j
    simp
  rw [h₁,h,mul_zero] at he
  exact hm he

end Turaudit.Eliminate
