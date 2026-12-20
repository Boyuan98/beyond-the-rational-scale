module

public import Audit.FKS
public import PrimeNumberTheoremAnd.StrongPNT

/-! Transfer the strong ordinary ψ estimate of the Prime Number Theorem and More project to the θ estimate for the extension-field construction. The quantitative input is proved in the imported module. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Aux
open Real Filter Asymptotics
open scoped Classical
theorem prime_error {c L : ℝ} (hl : 0 ≤ L) (hs : 2*c ≤ √L) :
    √(exp L) ≤ exp L * exp (-(c*√L)) := by
  rw [← exp_half, ← exp_add, exp_le_exp]
  nlinarith [sq_sqrt hl, mul_le_mul_of_nonneg_right hs (sqrt_nonneg L)]

theorem ordinary : OrdinaryPNT := by
  obtain ⟨c,hc,h⟩ := StrongPNT
  obtain ⟨C,hC,hψ⟩ := h.exists_pos
  obtain ⟨D,hD,hθ⟩ := Chebyshev.isBigO_psi_sub_theta_sqrt.exists_pos
  have ha : 0 < c/2 := by positivity
  have hr : Tendsto (fun L : ℝ => exp (c/2 * √L)) atTop atTop :=
    tendsto_exp_atTop.comp (tendsto_sqrt_atTop.const_mul_atTop ha)
  refine ⟨c/2,ha,?_⟩
  filter_upwards [eventually_ge_atTop (0:ℝ),
    tendsto_sqrt_atTop.eventually (eventually_ge_atTop (2*c)),
    hr.eventually (eventually_ge_atTop (C+D)),
    tendsto_exp_atTop.eventually hψ.bound, tendsto_exp_atTop.eventually hθ.bound]
    with L hL hs hl hp ht
  have hv : 0 < exp L * exp (-(c*√L)) := by positivity
  simp only [Pi.sub_apply, id_eq, norm_eq_abs, log_exp, ← sqrt_eq_rpow,
    neg_mul, abs_of_pos hv, ChebyshevPsi] at hp
  simp only [Pi.sub_apply, norm_eq_abs, abs_of_nonneg (sqrt_nonneg (exp L))] at ht
  rw [theta, abs_sub_comm]
  calc
    _ ≤ |exp L - Chebyshev.psi (exp L)| +
        |Chebyshev.psi (exp L) - Chebyshev.theta (exp L)| := abs_sub_le _ _ _
    _ ≤ C * (exp L * exp (-(c*√L))) + D * √(exp L) := by
      rw [abs_sub_comm (exp L)]
      exact add_le_add hp ht
    _ ≤ (C+D) * (exp L * exp (-(c*√L))) := by
      rw [add_mul]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (prime_error hL hs) hD.le)
    _ ≤ exp (c/2 * √L) * (exp L * exp (-(c*√L))) :=
      mul_le_mul_of_nonneg_right hl hv.le
    _ = exp L * exp (-(c/2 * √L)) := by
      rw [mul_left_comm, ← exp_add]
      ring_nf

end Turaudit.Aux
