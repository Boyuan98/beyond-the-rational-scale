module

public import Exact.Total

/-! Sharp asymptotic upper bound in ordinary hosts under the temporary degree cap. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Exact
open SimpleGraph Finset Core PlaneModel Filter Real
open scoped Classical

set_option exponentiation.threshold 50000
variable {k n b B : ℕ} {c z θ : ℝ} {Y : Condition k} {G : SimpleGraph (Fin n)}

theorem price (hc : 0<c) (hz : c<z) :
    ∃ θ : ℝ, 0<θ ∧ 2*θ<1 ∧ (1-2*θ)*z=c+3*θ := by
  have hp : 0<2*z+3 := by linarith
  let θ := (z-c)/(2*z+3)
  have h : θ*(2*z+3)=z-c := div_mul_cancel₀ _ hp.ne'
  refine ⟨θ,div_pos (sub_pos.mpr hz) hp,?_,by linarith⟩
  unfold θ
  rw [←mul_div_assoc,div_lt_iff₀ hp]
  linarith

theorem cap_upper (hk : Admissible k) (law : Mass.Law.{0,0} k) (hs : Strong Y b B)
    (hz : coeff (alpha k)<z) :
    ∀ᶠ n : ℕ in atTop, ∀ G : SimpleGraph (Fin n), Capped hk Y b G →
      (edges G:ℝ) ≤ z*mass k n := by
  have h₀ := hk.1
  have hα := (alpha_bounds (show 119≤k by omega)).1
  obtain ⟨θ,hθ,hθ',he⟩ := price (coeff_pos hα) hz
  let L := number k θ
  have hp : 0<L := number_pos k hθ
  have hu : 0<θ/L := by positivity
  have hv : 0<θ/L^2 := by positivity
  filter_upwards [eventually_gt_atTop 0,Atlas.exist hk law hs hθ (by linarith),
    Patch.rare hk law hs hθ hv,dust_small (by omega : 240≤k) hu] with n hn ha hr hd
  intro G hg
  obtain ⟨A⟩ := ha G hg
  have h := A.total hk.1 hn hθ hv (fun i j => hr G hg _ _ (A.P i) (A.P j))
  have hL : (Fintype.card A.I:ℝ)≤L := A.bound hn hθ
  have h₁ : (Fintype.card A.I:ℝ)*(dust n+noise n) ≤ θ*mass k n := by
    have hpos : 0≤dust n+noise n := by unfold dust noise LeafSupply.threshold;positivity
    apply (mul_le_mul hL hd hpos hp.le).trans
    rw [←mul_assoc,mul_div_cancel₀ _ hp.ne']
  have h₂ : (Fintype.card A.I:ℝ)^2*(θ/L^2*mass k n) ≤ θ*mass k n := by
    apply (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) hL 2)
      (mul_pos hv (mass_pos k hn)).le).trans
    rw [←mul_assoc,mul_div_cancel₀ _ (by positivity : L^2≠0)]
  apply (mul_le_mul_iff_right₀ (sub_pos.mpr hθ')).mp
  rw [← mul_assoc _ z,he]
  linarith only [h,h₁,h₂]

end Turaudit.Exact
