module

public import Audit.ProjectiveDistinct

/-! The saving of one projected coordinate exceeds the density loss. All pole terms and the discarded line at infinity are included. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Projective
open Finset Matrix Vectors PlaneModel Separation
open scoped Classical
open Real Filter
variable {k : ℕ}

theorem exponent (hk : 118≤k) :
    ((2*k-118:ℕ):ℝ)<k*(1+beta k) := by
  have he : (118:ℝ)≤k := by exact_mod_cast hk
  have h₀ : (0:ℝ)<k := by linarith
  rw [Nat.cast_sub (by omega)]
  push_cast
  unfold beta gamma
  field_simp
  nlinarith

theorem threshold (hk : 118≤k) (B : ℕ) :
    ∃ Q : ℕ, ∀ m : ℕ, Q≤m^k → 0<m ∧
      ((m^k+1+2*(k*m^k)+B*m^(2*k-118):ℕ):ℝ)<((m^k:ℕ):ℝ)^(1+beta k) := by
  let d := 2*k-118
  let T := 2*k+2+B
  have h₀ := sub_pos.mpr (exponent hk)
  obtain ⟨M,hM⟩ := eventually_atTop.mp (((tendsto_rpow_atTop h₀).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually (eventually_gt_atTop (T:ℝ)))
  refine ⟨M^k+1,?_⟩
  intro m hm
  have he : M<m := lt_of_not_ge fun h => (Nat.not_succ_le_self _)
    (hm.trans (Nat.pow_le_pow_left h _))
  have hpos : 0<m := by omega
  have h₁ : m^k≤m^d := Nat.pow_le_pow_right hpos (by unfold d;omega)
  have h₂ : 1≤m^d := pow_pos hpos _
  have hu : m^k+1+2*(k*m^k)+B*m^d≤T*m^d := by
    unfold T
    rw [add_mul,add_mul,mul_assoc]
    have := Nat.mul_le_mul_left k h₁
    omega
  have h' : (T:ℝ)<(m:ℝ)^((k:ℝ)*(1+beta k)-d) := hM _ he.le
  have hp : (0:ℝ)<m := by exact_mod_cast hpos
  rw [rpow_sub hp,rpow_natCast,rpow_natCast_mul hp.le,lt_div_iff₀ (by positivity)] at h'
  refine ⟨hpos,?_⟩
  rw [Nat.cast_pow]
  exact lt_of_le_of_lt (by exact_mod_cast hu) h'

end Turaudit.Projective
