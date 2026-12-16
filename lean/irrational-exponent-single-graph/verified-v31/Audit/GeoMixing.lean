module

public import Audit.GeoVariance

/-! Projective mixing for arbitrary indexed sets of distinct points and lines. The density is centred at 1/q; no enumeration of all projective coordinates is needed. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.GeoMix
open SimpleGraph Finset PG Module
open scoped Classical
variable {K V P L U : Type*} [Field K] [AddCommGroup V] [Module K V] {r : Reps K V P L}
variable [Fintype K] [Fintype L] [Fintype P] [FiniteDimensional K V]

theorem slice_variance (r : Reps K V P L) (hd : finrank K V=3) :
    (∑ x, fluctuation r (r.pt x)) ≤ (Fintype.card K:ℝ)*Fintype.card L := by
  let : Fintype V := Module.fintypeOfFintype (Module.finBasis K V)
  have hu : (0:ℝ)<Fintype.card Kˣ := by exact_mod_cast Fintype.card_pos
  apply (mul_le_mul_iff_right₀ hu).mp
  rw [← variance r hd]
  have hb : (∑ v ∈ univ.image (lift r), fluctuation r v) ≤ (∑ v, fluctuation r v) :=
    sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => sq_nonneg _)
  rw [sum_image (lift_inj r).injOn,Fintype.sum_prod_type] at hb
  simpa only [invariant,sum_const,card_univ,nsmul_eq_mul] using hb

def edges (r : Reps K V P L) := ∑ x, load r (r.pt x)

theorem mixing (r : Reps K V P L) (hd : finrank K V=3) :
    (edges r - (Fintype.card P:ℝ)*Fintype.card L/Fintype.card K)^2 ≤
    (Fintype.card P:ℝ)*((Fintype.card K:ℝ)*Fintype.card L) := by
  let f := fun x : P => load r (r.pt x) - (Fintype.card L:ℝ)/Fintype.card K
  have hs : ∑ x, f x=edges r - (Fintype.card P:ℝ)*Fintype.card L/Fintype.card K := by
    simp only [f,edges,sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul]
    ring
  rw [← hs]
  have hv : ∑ x, f x^2 ≤ (Fintype.card K:ℝ)*Fintype.card L := slice_variance r hd
  exact sq_sum_le_card_mul_sum_sq.trans
    (by rw [card_univ];exact mul_le_mul_of_nonneg_left hv (Nat.cast_nonneg _))

end Turaudit.GeoMix
