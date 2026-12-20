module

public import Exact.Sizes
public import Mathlib.Analysis.MeanInequalities

/-! Normalization of the mixing estimate. The same maximizer is used on both sides. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Exact
open Real Filter Topology Aux
open scoped Classical


variable {α t n a b q : ℝ} {k : ℕ}
def opt (α : ℝ) := (α-1)/α
def coeff (α : ℝ) := (α-1)^(α-1) / α^α

theorem alpha_large (hk : 240 ≤ k) : 4/3 < alpha k := by
  have hn : (240:ℝ) ≤ k := by exact_mod_cast hk
  obtain ⟨hw,hw',_⟩ := xi_bounds (by omega : 0<k)
  have hd := (Nat.cast_nonneg (α:=ℝ) k).trans_lt
    (den_bounds (by omega : 119 ≤ k) hw hw').1
  have hx : (k:ℝ) / den k (xi k) < 2/3 :=
    (div_lt_iff₀ hd).2 (by unfold den;linarith)
  unfold alpha exponent
  linarith

theorem opt_range (hα : 1 < α) : 0 < opt α ∧ opt α < 1 := by
  have hp : 0 < α := by linarith
  exact ⟨div_pos (by linarith) hp, (div_lt_one hp).2 (by linarith)⟩

theorem coeff_pos (hα : 1 < α) : 0 < coeff α :=
  div_pos (Real.rpow_pos_of_pos (by linarith) _) (Real.rpow_pos_of_pos (by linarith) _)

theorem opt_val (hα : 1 < α) : (1-opt α)*(opt α)^(α-1) = coeff α := by
  have hp : 0 < α := by linarith
  have h₁ : 1-opt α = 1/α := by unfold opt; field_simp; ring
  have h₂ : α^α = α * α^(α-1) := by rw [mul_comm,←Real.rpow_add_one hp.ne',sub_add_cancel]
  rw [h₁, opt,Real.div_rpow (by linarith) hp.le,coeff,h₂]
  ring

theorem maximize (hα : 1 < α) (ha : 0 ≤ a) (hb : 0 ≤ b) (hn : a+b ≤ n) :
    a*b^(α-1) ≤ coeff α*n^α := by
  have hp : 0 < α := by linarith
  have hx : 0 < α-1 := by linarith
  have h₁ : 0 < opt α := (opt_range hα).1
  have h₂ : 0 < 1-opt α := sub_pos.mpr (opt_range hα).2
  have hs : (1-opt α)+opt α = 1 := by ring
  have h := Real.geom_mean_le_arith_mean2_weighted h₂.le h₁.le
    (div_nonneg ha h₂.le) (div_nonneg hb h₁.le) hs
  rw [mul_div_cancel₀ _ h₂.ne',mul_div_cancel₀ _ h₁.ne'] at h
  have hw := Real.rpow_le_rpow (by positivity) (h.trans hn) hp.le
  have h₃ : opt α*α=α-1 := div_mul_cancel₀ _ hp.ne'
  rw [Real.mul_rpow (by positivity) (by positivity),
    ← Real.rpow_mul (by positivity),← Real.rpow_mul (by positivity),
    show (1-opt α)*α = 1 by linarith,h₃,Real.rpow_one,
    Real.div_rpow hb h₁.le] at hw
  apply le_trans _ (mul_le_mul_of_nonneg_left hw (coeff_pos hα).le)
  rw [← opt_val hα]
  exact le_of_eq (by field_simp)

theorem mix_identity (hn : 0 < n) (hq : 0 ≤ q) :
    (a*b/q - n*√q)/n^α =
      (a/n)*(b/n)/(q/n^(2-α)) - √((q/n^(2-α))*n^(-(3*α-4))) := by
  rw [sub_div]
  congr 1
  · rw [Real.rpow_sub hn,Real.rpow_two]
    rw [div_div_eq_mul_div]
    field_simp
  rw [Real.rpow_sub hn,Real.rpow_neg hn.le,Real.rpow_sub hn,Real.rpow_two,
    show 3*α = α*3 by ring,show α*3=α*((3:ℕ):ℝ) by norm_num, Real.rpow_mul_natCast hn.le]
  have eq : q/(n^2/n^α)*((n^α)^3/n^(4:ℝ))⁻¹ = n^2*q/(n^α)^2 := by
    rw [show (4:ℝ) = ((4:ℕ):ℝ) by norm_num,Real.rpow_natCast]
    field_simp
  rw [eq,Real.sqrt_div (by positivity), Real.sqrt_mul (by positivity),
    Real.sqrt_sq hn.le, Real.sqrt_sq (by positivity)]

theorem mixture {A B Q : ℕ → ℝ} (hα : 4/3 < α) (ht : 0 < t)
    (hQ0 : ∀ n, 0 ≤ Q n)
    (hA : Tendsto (fun n : ℕ => A n / n) atTop (𝓝 (1-t)))
    (hB : Tendsto (fun n : ℕ => B n / n) atTop (𝓝 t))
    (hQ : Tendsto (fun n : ℕ => Q n / (n:ℝ)^(2-α)) atTop (𝓝 (t^(2-α)))) :
    Tendsto (fun n : ℕ => (A n*B n/Q n-n*√(Q n))/(n:ℝ)^α)
      atTop (𝓝 ((1-t)*t^(α-1))) := by
  have hl := (hA.mul hB).div hQ (by positivity)
  have ht' := (tendsto_rpow_neg_atTop (by linarith : 0 < 3*α-4)).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))
  have h := hl.sub (hQ.mul ht').sqrt
  have hv : (1-t)*t/t^(2-α) = (1-t)*t^(α-1) := by
    rw [mul_div_assoc, show t/t^(2-α)=t^(α-1) from by
      simpa only [Real.rpow_one,show (1:ℝ)-(2-α)=α-1 by ring] using (Real.rpow_sub ht 1 (2-α)).symm]
  rw [mul_zero,Real.sqrt_zero,sub_zero,hv] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  exact (mix_identity (by positivity : (0:ℝ) < n) (hQ0 n)).symm

end Turaudit.Exact
