module

public import Audit.Interpolation
public import Mathlib.Tactic.LinearCombination

/-! Trace of the resolvent via the simple subextension, then the tower.
Only the full extension degree is assumed invertible. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Trace
open Polynomial Finset IntermediateField Module
open scoped IntermediateField

variable {F E L : Type*} [Field F] [Field E] [Field L] [Algebra F E] [Algebra F L]

theorem product_derivative {ι : Type*} (I : Finset ι) (u : ι → E) (y : E)
    (hn : ∀ i ∈ I, y ≠ u i) :
    eval y (derivative (∏ i ∈ I, (X - C (u i)))) =
      (∑ i ∈ I, (y - u i)⁻¹) * eval y (∏ i ∈ I, (X - C (u i))) := by
  classical
  induction I using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    have h := ih (fun j hj => hn j (mem_insert_of_mem hj))
    have hne : y - u i ≠ 0 := sub_ne_zero.mpr (hn i (mem_insert_self _ _))
    rw [prod_insert hi,sum_insert hi,derivative_mul,derivative_X_sub_C,eval_add,eval_mul,
      eval_mul,eval_mul,h,eval_one,eval_sub,eval_X,eval_C]
    field_simp

theorem product_embeddings (Ω : Type*) [Field Ω] [Algebra F Ω] [IsAlgClosed Ω]
    [FiniteDimensional F E] [Algebra.IsSeparable F E] (pb : PowerBasis F E) :
    (∏ σ : E →ₐ[F] Ω, (X - C (σ pb.gen))) =
      (minpoly F pb.gen).map (algebraMap F Ω) := by
  classical
  have hsep : (minpoly F pb.gen).Separable := Algebra.IsSeparable.isSeparable F pb.gen
  let m := (minpoly F pb.gen).aroots Ω
  have hn : m.Nodup := nodup_roots hsep.map
  calc
    _ = ∏ y : {z // z ∈ m}, (X - C y.val) := by
      apply Fintype.prod_equiv pb.liftEquiv'
      intro σ
      rw [PowerBasis.liftEquiv'_apply_coe]
    _ = ∏ y ∈ m.toFinset, (X - C y) :=
      Finset.prod_mem_multiset m (fun y => X - C y.val) (fun y => X - C y) (fun _ => rfl)
    _ = (Multiset.map (fun y => X - C y) m).prod := by
      rw [Finset.prod_eq_multiset_prod,Multiset.toFinset_val,Multiset.dedup_eq_self.mpr hn]
    _ = _ := ((IsAlgClosed.splits _).eq_prod_roots_of_monic
      ((minpoly.monic (IsIntegral.of_finite F pb.gen)).map _)).symm

theorem resolvent_generator [FiniteDimensional F E] [Algebra.IsSeparable F E]
    (pb : PowerBasis F E) (b : F) (hne : algebraMap F E b ≠ pb.gen) :
    eval b (derivative (minpoly F pb.gen)) =
      Algebra.trace F E ((algebraMap F E b - pb.gen)⁻¹) * eval b (minpoly F pb.gen) := by
  classical
  let Ω := AlgebraicClosure F
  apply FaithfulSMul.algebraMap_injective F Ω
  rw [map_mul,trace_eq_sum_embeddings,← eval_map_apply, ← derivative_map,
    ← eval_map_apply, ← product_embeddings]
  have hne' : ∀ σ : E →ₐ[F] Ω, ∀ _ : σ ∈ Finset.univ, algebraMap F Ω b ≠ σ pb.gen := by
    intro σ _
    rw [← σ.commutes]
    exact σ.injective.ne hne
  rw [product_derivative univ (fun σ : E →ₐ[F] Ω => σ pb.gen) _ hne']
  simp only [map_inv₀,map_sub,AlgHom.commutes]

def meanTrace (F : Type*) {L : Type*} [Field F] [Field L] [Algebra F L] :
    L →ₗ[F] F := (finrank F L : F)⁻¹ • Algebra.trace F L

theorem resolvent [FiniteDimensional F L] [Algebra.IsSeparable F L]
    (hA : (finrank F L : F) ≠ 0) (x : L) (b : F) (hne : algebraMap F L b ≠ x) :
    eval b (derivative (minpoly F x)) = ((minpoly F x).natDegree : F) *
      meanTrace F ((algebraMap F L b - x)⁻¹) * eval b (minpoly F x) := by
  let E₀ := F⟮x⟯
  let y := AdjoinSimple.gen F x
  have hy : algebraMap F E₀ b ≠ y := by
    intro e
    apply hne
    rw [IsScalarTower.algebraMap_apply F E₀ L, e]
    exact AdjoinSimple.algebraMap_gen F x
  have hx := IsIntegral.of_finite F x
  have h := resolvent_generator (adjoin.powerBasis hx) b
    (by rw [adjoin.powerBasis_gen]; exact hy)
  rw [adjoin.powerBasis_gen, minpoly_gen] at h
  rw [h]
  congr 1
  have he : algebraMap E₀ L ((algebraMap F E₀ b - y)⁻¹) = (algebraMap F L b - x)⁻¹ := by
    rw [map_inv₀,map_sub,← IsScalarTower.algebraMap_apply F E₀ L]
    rfl
  rw [← he,meanTrace,LinearMap.smul_apply,smul_eq_mul,
    ← Algebra.trace_trace (S := E₀) (T := L), Algebra.trace_algebraMap,map_nsmul,nsmul_eq_mul]
  have hf : ((minpoly F x).natDegree : F) * (finrank E₀ L : F) = (finrank F L : F) := by
    rw [← Nat.cast_mul,← adjoin.finrank hx, finrank_mul_finrank]
  change Algebra.trace F E₀ ((algebraMap F E₀ b-y)⁻¹) = _
  field_simp
  rw [← hf]
  ring

end Turaudit.Trace
