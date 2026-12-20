module

public import Audit.PerturbGrowth

/-! A single lower order threshold controls all trial counts and the number of summands for additive coverage. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Perturb
open Finset Matrix Fibre Slice OrbitRows
open scoped Classical
open Real Filter
variable {k b q v : ℕ}

def Enough (k b T q : ℕ) :=
  ∀ v : ℕ, (q:ℝ)^(beta k)≤v → 4*T*q^b<q*v^b ∧
    ∀ s : ℕ, q*v^b≤2*q^b*s → q<s^(3*k)

theorem enough (hk : 1<k) (hb : b*117+1=k) (T : ℕ) :
    ∀ᶠ q : ℕ in atTop, Enough k b T q := by
  have hk' : (0:ℝ)<k := by exact_mod_cast (show 0<k by omega)
  have h₁ := (tendsto_rpow_atTop (by unfold loss;positivity : 0<loss k)).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))
  have h₂ := (tendsto_rpow_atTop (sub_pos.mpr (margin hk hb))).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [h₁.eventually (eventually_gt_atTop (4*(T:ℝ))),
    h₂.eventually (eventually_ge_atTop 2),eventually_gt_atTop 1] with q ha hc hq
  change 4*(T:ℝ)<(q:ℝ)^(loss k) at ha
  change 2≤(q:ℝ)^(expected k b-loss k) at hc
  have hq' : (1:ℝ)<q := by exact_mod_cast hq
  have hq₀ : (0:ℝ)<q := by linarith
  intro v hv
  have hs : 2*(q:ℝ)^(loss k)*(q:ℝ)^b≤(q:ℝ)*(v:ℝ)^b := by
    apply le_trans _ (lower hq₀ hv b)
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    exact (mul_le_mul_of_nonneg_right hc (rpow_nonneg hq₀.le _)).trans_eq
      (by rw [←rpow_add hq₀,sub_add_cancel])
  constructor
  · have h : 4*(T:ℝ)*(q:ℝ)^b < (q:ℝ)*(v:ℝ)^b :=
      lt_of_lt_of_le (mul_lt_mul_of_pos_right (by linarith : 4*(T:ℝ)<2*(q:ℝ)^(loss k))
        (by positivity)) hs
    exact_mod_cast h
  intro s h
  apply large hk hq'
  have h' : (q:ℝ)*(v:ℝ)^b ≤ 2*(q:ℝ)^b*s := by exact_mod_cast h
  apply le_of_mul_le_mul_right _ (show 0<(q:ℝ)^b by positivity)
  linarith only [hs,h']

end Turaudit.Perturb
