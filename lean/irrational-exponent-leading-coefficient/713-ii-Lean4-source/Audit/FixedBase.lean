module

public import Audit.Intercept
public import Audit.FieldRatio

/-! Artin's degree formula, specialised to the automorphism actually
selected in §§3 and 6. No assumption of a generator of the absolute
Frobenius group. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.PlaneField
open Module IntermediateField
open scoped Classical
variable {F K : Type*} [Field F] [Field K]

theorem degree_of_fixed [Algebra F K] [FiniteDimensional F K]
    {σ : K ≃ₐ[F] K} (h : Trace.FixedBase σ) : finrank F K = orderOf σ := by
  have he : fixedField (Subgroup.zpowers σ) = ⊥ := by
    apply eq_bot_iff.mpr
    intro x hx
    have hh := (mem_fixedField_iff _ x).mp hx σ (Subgroup.mem_zpowers σ)
    exact mem_bot.mpr (h x hh)
  have hf := finrank_fixedField_eq_card (Subgroup.zpowers σ)
  rw [he,finrank_bot',Nat.card_zpowers] at hf
  exact hf

def fix (σ : K ≃+* K) : Subfield K := σ.toRingHom.eqLocusField (RingHom.id K)

def over_fix (σ : K ≃+* K) : K ≃ₐ[fix σ] K :=
  { σ with commutes' := fun x => x.property }

theorem over_fix_base (σ : K ≃+* K) : Trace.FixedBase (over_fix σ) :=
  fun x hx => ⟨⟨x,hx⟩,rfl⟩

theorem fixed_degree [Finite K] (σ : K ≃+* K) : finrank (fix σ) K = orderOf σ := by
  let f : (K ≃ₐ[fix σ] K) →* (K ≃+* K) :=
    { toFun := AlgEquiv.toRingEquiv
      map_one' := rfl
      map_mul' := fun _ _ => rfl }
  have he := orderOf_injective f AlgEquiv.toRingEquiv_injective (over_fix σ)
  exact (degree_of_fixed (over_fix_base σ)).trans he.symm

theorem outer_size [Fintype K] {k : ℕ} (hk : k.Prime) (σ : K ≃+* K)
    (h : σ^k=1) (hn : ∃ x : K, σ x ≠ x) :
    finrank (fix σ) K = k ∧ Fintype.card K = (Nat.card (fix σ))^k := by
  have hd := (fixed_degree σ).trans (Select.order_prime hk σ h hn)
  refine ⟨hd,?_⟩
  rw [Fintype.card_eq_nat_card,Module.natCard_eq_pow_finrank (K:=fix σ) (V:=K),hd]

end Turaudit.PlaneField
