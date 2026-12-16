module

public import Audit.GeoRows

/-! The factor q−1 in the vector space variance is exactly the number of distinct nonzero scalar representatives of each projective point. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.GeoMix
open SimpleGraph Finset PG Module
open scoped Classical
variable {K V P L U : Type*} [Field K] [AddCommGroup V] [Module K V] {r : Reps K V P L}

def lift (r : Reps K V P L) (z : Kˣ × P) : V := (z.1:K) • r.pt z.2

theorem lift_inj (r : Reps K V P L) : Function.Injective (lift r) := by
  rintro ⟨a,x⟩ ⟨b,y⟩ h
  change (a:K) • r.pt x = (b:K) • r.pt y at h
  have hx : x=y := by
    apply r.pt_inj _ _ ((a:K)⁻¹*b)
    simpa [smul_smul] using congrArg (fun z : V => (a:K)⁻¹ • z) h
  subst y
  have ha : ((a:K)-b) • r.pt x = 0 := by rw [sub_smul,h,sub_self]
  exact Prod.ext (Units.ext (sub_eq_zero.mp ((smul_eq_zero.mp ha).resolve_right (r.pt0 x)))) rfl

theorem lift_hit (r : Reps K V P L) (a : Kˣ) (x : P) (i : L) :
    hit r (lift r (a,x)) i=hit r (r.pt x) i := by
  simp [hit,lift]

variable [Fintype K] [Fintype L]

def fluctuation (r : Reps K V P L) (v : V) :=
  (load r v - (Fintype.card L:ℝ)/Fintype.card K)^2

theorem invariant (r : Reps K V P L) (a : Kˣ) (x : P) :
    fluctuation r (lift r (a,x))=fluctuation r (r.pt x) := by
  simp only [fluctuation,load,lift_hit]

theorem variance [FiniteDimensional K V] [Fintype V]
    (r : Reps K V P L) (hd : finrank K V=3) :
    (∑ v, fluctuation r v)=(Fintype.card Kˣ:ℝ)*((Fintype.card K:ℝ)*Fintype.card L) := by
  have hp : (0:ℝ)<Fintype.card K := by exact_mod_cast Fintype.card_pos
  have hc : (Fintype.card Kˣ:ℝ)=(Fintype.card K:ℝ)-1 := by
    rw [Fintype.card_units,Nat.cast_sub (Nat.succ_le_of_lt Fintype.card_pos),Nat.cast_one]
  have hv : Fintype.card V=Fintype.card K^3 := by rw [card_eq_pow_finrank (K:=K),hd]
  simp only [fluctuation,sub_sq,sum_add_distrib,sum_sub_distrib,← sum_mul,← mul_sum,first r hd,
    second r hd,sum_const,card_univ,nsmul_eq_mul,hv,hc,Nat.cast_pow]
  field_simp
  ring

end Turaudit.GeoMix
