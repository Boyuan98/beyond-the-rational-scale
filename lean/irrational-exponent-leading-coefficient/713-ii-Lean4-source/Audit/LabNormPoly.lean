module

public import Audit.LabInputs
public import Mathlib.Algebra.Polynomial.Lifts

/-! The original norm polynomial of the draft, including all repeated conjugates. The product descends to the base field because the chosen automorphism permutes its factors. -/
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
open Polynomial

def conjugateProduct (F : Type) [Field F] [Algebra F L] (x : L) : L[X] :=
  ∏ τ : L ≃ₐ[F] L, (X-Polynomial.C (τ x))

theorem invariant (σ : L ≃ₐ[F] L) (x : L) :
    (conjugateProduct F x).map σ.toAlgHom.toRingHom=conjugateProduct F x := by
  unfold conjugateProduct
  rw [Polynomial.map_prod]
  apply Fintype.prod_equiv (Equiv.mulLeft σ)
  intro τ
  rw [Polynomial.map_sub,Polynomial.map_X,Polynomial.map_C]
  rfl

include A in
theorem descend (x : L) : ∃ f : F[X], f.map (algebraMap F L)=conjugateProduct F x := by
  apply (Polynomial.mem_lifts _).mp
  apply (Polynomial.lifts_iff_coeff_lifts _).mpr
  intro n
  apply A.base
  have he := congrArg (fun f : L[X] => f.coeff n) (invariant A.σ x)
  simp only [coeff_map] at he
  exact he

def Seed.normPoly (x : L) := (descend A x).choose

theorem Seed.normPoly_map (x : L) :
    (A.normPoly x).map (algebraMap F L)=conjugateProduct F x :=
  (descend A x).choose_spec

theorem Seed.automorphisms : Function.Bijective (fun i : Fin s => A.σ^i.val) := by
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  have he := A.dim.trans (PlaneField.degree_of_fixed A.base)
  refine ⟨?_,?_⟩
  · intro i j h
    exact Fin.ext (pow_injOn_Iio_orderOf (i.isLt.trans_eq he) (j.isLt.trans_eq he) h)
  rw [Fintype.card_fin,←Nat.card_eq_fintype_card,IsGalois.card_aut_eq_finrank,A.dim]

theorem Seed.normPoly_iterate (x : L) :
    (A.normPoly x).map (algebraMap F L)=∏ i : Fin s, (X-Polynomial.C ((A.σ^i.val) x)) := by
  rw [A.normPoly_map]
  exact (Fintype.prod_bijective _ A.automorphisms _ _ (fun _ => rfl)).symm

theorem Seed.normPoly_monic (x : L) : (A.normPoly x).Monic := by
  apply (algebraMap F L).injective.monic_map_iff.mpr
  rw [A.normPoly_map]
  exact monic_prod_X_sub_C _ _

theorem Seed.normPoly_degree (x : L) : (A.normPoly x).natDegree=s := by
  rw [← natDegree_map (algebraMap F L),A.normPoly_iterate,
    natDegree_prod_of_monic _ _ (fun _ _ => monic_X_sub_C _)]
  simp

end Turaudit.LabBuilder
