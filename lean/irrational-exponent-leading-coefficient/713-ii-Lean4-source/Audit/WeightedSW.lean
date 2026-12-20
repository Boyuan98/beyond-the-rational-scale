module

public import Audit.SharpCover
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! The precise weighted Siegel–Walfisz input needed in §4.4.
The SW estimate is a hypothesis. Proper prime powers are handled here. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Analytic
open Finset Real Filter ArithmeticFunction Chebyshev

def psiAP (q : ℕ) (x : ℝ) :=
  ∑ n ∈ Ioc 0 ⌊x⌋₊ with n ≡ 1 [MOD q], vonMangoldt n

def SW3 : Prop :=
  ∃ A c : ℝ, 0 < A ∧ 0 < c ∧ ∀ᶠ L : ℝ in atTop, ∀ q : ℕ, 0 < q → (q:ℝ) ≤ L^3 →
    |psiAP q (exp L) - exp L / q.totient| ≤ exp L * (A * exp (-(c * √L)))

def PrimeError : Prop :=
  ∀ᶠ L : ℝ in atTop, ∀ q : ℕ, 0 < q → (q:ℝ) ≤ L^3 →
    |(q.totient:ℝ)*thetaAP q 1 (exp L) - exp L| ≤ exp L * (1 / (16*L^2))

theorem proper (q : ℕ) (x : ℝ) :
    |psiAP q x - thetaAP q 1 x| ≤ psi x - theta x := by
  rw [← Real.norm_eq_abs,psi_sub_theta_eq_sum_not_prime,psiAP,thetaAP]
  simp_rw [sum_filter, ← sum_sub_distrib, ite_and]
  refine (norm_sum_le _ _).trans (sum_le_sum fun n _ => ?_)
  split_ifs <;> simp [*,vonMangoldt_apply_prime,abs_of_nonneg]

theorem decay_linear (A : ℝ) {c : ℝ} (hc : 0 < c) (n : ℕ) :
    ∀ᶠ L : ℝ in atTop, A * (L^n * exp (-(c*L))) ≤ 1 := by
  have h := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero n c hc).const_mul A
  rw [mul_zero] at h
  filter_upwards [h.eventually_le_const (show (0:ℝ)<1 by norm_num)] with L hL
  simpa only [rpow_natCast,neg_mul] using hL

theorem decay_root (A : ℝ) {c : ℝ} (hc : 0 < c) (n : ℕ) :
    ∀ᶠ L : ℝ in atTop, A * (L^n * exp (-(c*√L))) ≤ 1 := by
  filter_upwards [Real.tendsto_sqrt_atTop.eventually (decay_linear A hc (2*n)),
    eventually_ge_atTop (0:ℝ)] with L h hL
  rw [pow_mul,sq_sqrt hL] at h
  exact h

theorem simplify (h : SW3) : PrimeError := by
  obtain ⟨A,c,hA,hc,hSW⟩ := h
  filter_upwards [hSW,decay_linear 64 (by norm_num : (0:ℝ)<1/2) 6,decay_root (32*A) hc 5,
    eventually_gt_atTop (0:ℝ)] with L hψ hp he hL
  intro q hq hq'
  have hφ : 0 < (q.totient:ℝ) := by exact_mod_cast Nat.totient_pos.mpr hq
  have hφ' : (q.totient:ℝ) ≤ L^3 :=
    (show (q.totient:ℝ) ≤ q by exact_mod_cast Nat.totient_le q).trans hq'
  have h₁ : |thetaAP q 1 (exp L) - psiAP q (exp L)| ≤
      2 * exp (L/2) * L := by
    rw [abs_sub_comm]
    apply (proper q _).trans
    simpa only [log_exp,exp_half] using
      psi_sub_theta_le (show 1 ≤ exp L from one_le_exp hL.le)
  have h₂ := hψ q hq hq'
  have hp₁ : L^3 * (2 * exp (L/2) * L) ≤ exp L / (32*L^2) := by
    rw [show L/2=L+-(1/2*L) by ring,exp_add]
    rw [le_div_iff₀ (by positivity)]
    convert mul_le_mul_of_nonneg_left hp (exp_pos L).le using 1 <;> ring
  have he₁ : L^3 * (exp L * (A * exp (-(c*√L)))) ≤ exp L / (32*L^2) := by
    rw [le_div_iff₀ (by positivity)]
    convert mul_le_mul_of_nonneg_left he (exp_pos L).le using 1 <;> ring
  have ht := (abs_sub_le _ _ _).trans (add_le_add h₁ h₂)
  rw [show (q.totient:ℝ)*thetaAP q 1 (exp L) - exp L =
      (q.totient:ℝ)*(thetaAP q 1 (exp L)-exp L/q.totient) by
      rw [mul_sub,mul_div_cancel₀ _ hφ.ne'],abs_mul,abs_of_pos hφ]
  apply (mul_le_mul hφ' ht (abs_nonneg _) (by positivity)).trans
  rw [mul_add]
  exact (add_le_add hp₁ he₁).trans (le_of_eq (by ring))

end Turaudit.Analytic
