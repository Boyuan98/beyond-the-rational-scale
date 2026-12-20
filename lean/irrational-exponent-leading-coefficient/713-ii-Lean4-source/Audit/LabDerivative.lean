module

public import Audit.LabNormPoly

/-! Prescribe exactly the two polynomials N'/s and N minus the binomial. The trace calculation counts every automorphism, even when several send the input to the same conjugate. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.LabBuilder
open Finset Module Readout
open scoped Classical
variable {F L : Type} [Field F] [Field L] [Algebra F L]
    {k s d₀ p : ℕ}
variable (A : Seed k s d₀ p F L)
variable [Fintype F] [Fintype L]
variable [CharP F p]
open Polynomial

omit [CharP F p] in
theorem Seed.logderivative (x : L) (c : F) (hx : algebraMap F L c≠x) :
    eval c (derivative (A.normPoly x)) =
      Algebra.trace F L ((algebraMap F L c-x)⁻¹) * eval c (A.normPoly x) := by
  apply (algebraMap F L).injective
  rw [map_mul,trace_eq_sum_automorphisms,←eval_map_apply,←derivative_map,
    ←eval_map_apply,A.normPoly_map]
  have he : ∀ τ : L ≃ₐ[F] L, ∀ _ : τ∈univ, algebraMap F L c≠τ x := by
    intro τ _
    rw [←τ.commutes]
    exact τ.injective.ne hx
  unfold conjugateProduct
  rw [Trace.product_derivative univ (fun τ : L ≃ₐ[F] L => τ x) _ he]
  simp only [map_inv₀,map_sub,AlgEquiv.commutes]

def Seed.firstPoly (x : L) := Polynomial.C ((s:F)⁻¹)*derivative (A.normPoly x)

def Seed.secondPoly (x : L) (c : F) := A.normPoly x-(X^s-Polynomial.C c)

theorem Seed.exact_slots (x : L) (c : F) :
    ∃ u v, Trace.numerator (Trace.meanTrace F) u A.z s=A.firstPoly x ∧
      Trace.numerator (Trace.meanTrace F) v A.z s=A.secondPoly x c := by
  have hs := A.lo.trans A.hi
  have h₁ : (A.firstPoly x).natDegree<s := by
    apply lt_of_le_of_lt (natDegree_C_mul_le _ _)
    have ht := A.normPoly_degree x
    exact (natDegree_derivative_lt (show (A.normPoly x).natDegree≠0 by rw [ht];exact hs.ne')).trans_eq ht
  have h₂ : (A.secondPoly x c).natDegree<s :=
    IsMonicOfDegree.natDegree_sub_lt hs.ne'
      ⟨A.normPoly_degree x,A.normPoly_monic x⟩
      ⟨natDegree_X_pow_sub_C c,monic_X_pow_sub_C c hs.ne'⟩
  obtain ⟨u,hu⟩ := Trace.prescribe A.σ A.eig A.nz A.ord hs A.s_ne h₁
  obtain ⟨v,hv⟩ := Trace.prescribe A.σ A.eig A.nz A.ord hs A.s_ne h₂
  exact ⟨u,v,hu,hv⟩

theorem Seed.identity {x u v : L} {c : F} (hc : A.z^s=algebraMap F L c)
    (hx : x∈A.inputs)
    (hu : Trace.numerator (Trace.meanTrace F) u A.z s=A.firstPoly x)
    (hv : Trace.numerator (Trace.meanTrace F) v A.z s=A.secondPoly x c) :
    Trace.Identity F x A.z u v := by
  intro b
  have hh := Trace.base_denominator A.σ A.eig A.nz A.ord (A.lo.trans A.hi) hc A.z_out b
  apply mul_left_cancel₀ hh
  rw [mul_left_comm,mul_add,mul_one,
    ←Trace.numerator_eval _ _ A.z s c b hc (A.z_out b),
    ←Trace.numerator_eval _ _ A.z s c b hc (A.z_out b),hu,hv]
  simp only [Seed.firstPoly,Seed.secondPoly,eval_mul,eval_C,eval_sub,eval_pow,eval_X,
    A.logderivative x b (A.outside hx b),Trace.meanTrace,LinearMap.smul_apply,smul_eq_mul,A.dim]
  ring

end Turaudit.LabBuilder
