module

public import Audit.ProjectiveMatrices

/-! Four affine test points recover a projective transformation. The parallelogram identity also works in characteristic two. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Projective
open Finset Matrix Vectors PlaneModel Separation
open scoped Classical
variable {k n d : ℕ} {K R S : Type} [Field K] [CommRing R] [CommRing S]

theorem entry (A : Mat K) (z : K × K) (j : Fin 3) :
    (A *ᵥ point z) j=A j 0*z.1+A j 1*z.2+A j 2 := by
  simp [point,mulVec,dotProduct,Fin.sum_univ_succ,add_assoc]

theorem fixed_scalar {a b c d : K}
    (h : a • point ((0:K),0)+b • point ((1:K),1)=
      c • point ((1:K),0)+d • point ((0:K),1)) : c=a ∧ d=a := by
  have h₀ : a*0+b*1=c*1+d*0 := congrFun h 0
  have h₁ : a*0+b*1=c*0+d*1 := congrFun h 1
  have h₂ : a*1+b*1=c*1+d*1 := congrFun h 2
  constructor
  · linear_combination h₁-h₂
  linear_combination h₀-h₂

theorem four {A B : Mat K} (hb : B.det≠0)
    (h : ∀ z : K × K, Rel (A *ᵥ point z) (B *ᵥ point z)) : Equivalent A B := by
  obtain ⟨a,ha,he⟩ := h (0,0)
  obtain ⟨b,_,hf⟩ := h (1,1)
  obtain ⟨c,_,hg⟩ := h (1,0)
  obtain ⟨d,_,hh⟩ := h (0,1)
  have hu : point ((0:K),0)+point ((1:K),1)=point ((1:K),0)+point ((0:K),1) := by
    funext i
    fin_cases i <;> simp [point]
  have hv : c=a ∧ d=a := by
    apply fixed_scalar (b:=b)
    apply inj hb
    rw [mulVec_add,mulVec_smul,mulVec_smul,←he,←hf,←mulVec_add,hu,
      mulVec_add,hg,hh,mulVec_add,mulVec_smul,mulVec_smul]
  obtain ⟨rfl,rfl⟩ := hv
  refine ⟨_,ha,?_⟩
  ext i j
  have h0 := congrFun he i
  have h1 := congrFun hg i
  have h2 := congrFun hh i
  simp only [entry,Pi.smul_apply,smul_eq_mul,mul_zero,mul_one,zero_add,
    add_zero] at h0 h1 h2
  rw [Matrix.smul_apply,smul_eq_mul]
  fin_cases j
  · simpa only [h0, mul_add, add_left_inj] using! h1
  · simpa only [h0, mul_add, add_left_inj] using! h2
  exact h0

end Turaudit.Projective
