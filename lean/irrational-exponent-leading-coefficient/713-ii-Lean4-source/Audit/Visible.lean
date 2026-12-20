module

public import Audit.FixedBase
public import Mathlib.LinearAlgebra.Eigenspace.Minpoly

/-! §3.1 and §3.3: the actual subgroup of visible eigenvalues.
Its order divides the extension degree. For Frobenius it is the full
degree when the degree divides the cardinality of the unit group. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Trace
open Module FiniteField
open scoped Classical

variable {F L : Type*} [Field F] [Field L] [Algebra F L]
  {σ : L ≃ₐ[F] L}

def visible (σ : L ≃ₐ[F] L) : Subgroup Fˣ where
  carrier := {g | ∃ z : L, z ≠ 0 ∧ σ z = algebraMap F L g * z}
  one_mem' := ⟨1,one_ne_zero,by simp⟩
  mul_mem' := by
    rintro g h ⟨x,hx,he⟩ ⟨y,hy,hf⟩
    refine ⟨x*y,mul_ne_zero hx hy,?_⟩
    rw [map_mul,he,hf,Units.val_mul,map_mul]
    ring
  inv_mem' := by
    rintro g ⟨x,hx,he⟩
    refine ⟨x⁻¹,inv_ne_zero hx,?_⟩
    rw [map_inv₀,he,Units.val_inv_eq_inv_val,map_inv₀,mul_inv]

theorem eigen_iter {g : Fˣ} {z : L} (h : σ z = algebraMap F L g*z) (i : ℕ) :
    (σ^i) z = algebraMap F L (↑(g^i):F)*z := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [pow_succ',AlgEquiv.mul_apply,ih,map_mul,AlgEquiv.commutes,h,
      pow_succ,Units.val_mul,map_mul,mul_assoc]

variable [Fintype F] [Fintype L]

omit [Fintype F] in
theorem visible_order (hf : FixedBase σ) {g : Fˣ} (hg : g ∈ visible σ) :
    orderOf g ∣ finrank F L := by
  obtain ⟨z,hz,he⟩ := hg
  have hh := eigen_iter he (orderOf σ)
  rw [pow_orderOf_eq_one,AlgEquiv.one_apply] at hh
  rw [PlaneField.degree_of_fixed hf]
  apply orderOf_dvd_of_pow_eq_one
  apply Units.ext
  apply (algebraMap F L).injective
  rw [Units.val_one,map_one]
  exact mul_right_cancel₀ hz (hh.symm.trans (one_mul _).symm)

theorem visible_dvd (hf : FixedBase σ) :
    Fintype.card (visible σ) ∣ finrank F L := by
  obtain ⟨g,hg⟩ := IsCyclic.exists_ofOrder_eq_natCard (α:=visible σ)
  rw [Nat.card_eq_fintype_card] at hg
  rw [← hg,← orderOf_injective (visible σ).subtype Subtype.val_injective g]
  exact visible_order hf g.property

theorem frob_base (F L : Type*) [Field F] [Field L] [Fintype F] [Algebra F L]
    [Algebra.IsAlgebraic F L] : FixedBase (frobeniusAlgEquivOfAlgebraic F L) := by
  intro x hx
  rw [frobeniusAlgEquivOfAlgebraic_apply] at hx
  exact Select.in_subfield _ hx

theorem frob_visible (L : Type*) [Field L] [Fintype L] [Algebra F L]
    (g : Fˣ) (h : orderOf g ∣ finrank F L) :
    g ∈ visible (frobeniusAlgEquivOfAlgebraic F L) := by
  have hpow := orderOf_dvd_iff_pow_eq_one.mp h
  have he : (g:F)^finrank F L=1 := by rw [← Units.val_pow_eq_pow_val,hpow,Units.val_one]
  have hr : (minpoly F (frobeniusAlgHom F L).toLinearMap).IsRoot (g:F) := by
    rw [minpoly_frobeniusAlgHom,Polynomial.IsRoot.def]
    simp [he]
  obtain ⟨z,hz⟩ := (Module.End.hasEigenvalue_of_isRoot hr).exists_hasEigenvector
  refine ⟨z,hz.2,?_⟩
  rw [← Algebra.smul_def]
  exact hz.apply_eq_smul

theorem frob_generator (F L : Type*) [Field F] [Fintype F] [Field L] [Fintype L] [Algebra F L]
    (hd : finrank F L ∣ Fintype.card F-1) :
    ∃ g : Fˣ, orderOf g = finrank F L ∧
      g ∈ visible (frobeniusAlgEquivOfAlgebraic F L) := by
  obtain ⟨a,ha⟩ := IsCyclic.exists_ofOrder_eq_natCard (α:=Fˣ)
  rw [Nat.card_eq_fintype_card,Fintype.card_units] at ha
  have hn : orderOf a ≠ 0 := orderOf_pos a |>.ne'
  have he := orderOf_pow_orderOf_div hn (show finrank F L ∣ orderOf a by rw [ha];exact hd)
  exact ⟨_,he,frob_visible L _ (dvd_of_eq he)⟩

theorem frob_card (F L : Type*) [Field F] [Fintype F] [Field L] [Fintype L] [Algebra F L]
    (hd : finrank F L ∣ Fintype.card F-1) :
    Fintype.card (visible (frobeniusAlgEquivOfAlgebraic F L)) = finrank F L := by
  let σ := frobeniusAlgEquivOfAlgebraic F L
  obtain ⟨g,hg,hm⟩ := frob_generator F L hd
  apply Nat.dvd_antisymm (visible_dvd (frob_base F L))
  have ha := orderOf_injective (visible σ).subtype Subtype.val_injective (⟨g,hm⟩ : visible σ)
  rw [← hg]
  exact ha.symm ▸ (orderOf_dvd_card (x:=(⟨g,hm⟩ : visible σ)))

end Turaudit.Trace
