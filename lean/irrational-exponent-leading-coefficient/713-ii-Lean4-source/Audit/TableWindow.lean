module

public import Audit.TablePool
public import Audit.LossConstants

/-! Compare the small exponents with fixed numerical constants and choose the order only after k has been fixed. -/
@[expose] public section
set_option autoImplicit false
set_option exponentiation.threshold 50000
noncomputable section
namespace Turaudit.Boards
open SimpleGraph Finset Filter Real
open scoped Classical
variable {N e b h : ℝ} {k n q : ℕ} {s : UnitScale}

def epsilon : ℝ := 1 / 10^15

structure Window (N e b : ℝ) : Prop extends LossPower.Scale N e b where
  reserve : 10000*e ≤ b
  slack : 5000*e ≤ epsilon
  rounding : 2 ≤ N^(e/10000)

theorem eta_room (hk : 10^40 < k) : 10000*eta k ≤ delta k ∧ 5000*eta k ≤ epsilon := by
  have ht : (10^20:ℝ)^2 < k := by exact_mod_cast (show (10^20)^2 < k by omega)
  have hu := Real.lt_sqrt_of_sq_lt ht
  have hv : (10000:ℝ)^2 < Real.sqrt k := lt_trans (by norm_num) hu
  have hw := Real.lt_sqrt_of_sq_lt hv
  have h₁ : 0 < Real.sqrt k := by linarith
  have h₂ : 0 < Real.sqrt (Real.sqrt k) := by linarith
  have h₃ := Real.sq_sqrt h₁.le
  unfold eta delta epsilon
  constructor
  · field_simp
    nlinarith
  · field_simp
    linarith

theorem window_eventually (hk : 10^40 < k) :
    ∀ᶠ n : ℕ in atTop, Window (Real.sqrt n) (eta k) (delta k) := by
  obtain ⟨he,ht,hd,hu⟩ := LossPower.eta_delta hk
  obtain ⟨hr,hs⟩ := eta_room hk
  have hx := Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  have hy := (tendsto_rpow_atTop he).comp hx
  have hz := (tendsto_rpow_atTop (show 0<eta k/10000 by positivity)).comp hx
  filter_upwards [hx.eventually (eventually_gt_atTop 1),hy.eventually (eventually_ge_atTop 2080),
    hz.eventually (eventually_ge_atTop 2)] with n hn h₀ h₁
  exact ⟨⟨hn,he,ht,hd,hu,h₀⟩,hr,hs,h₁⟩

theorem Window.positive (h : Window N e b) : 0<N := zero_lt_one.trans h.one

theorem Window.minor (h : Window N e b) : 20000*e ≤ 1 := by linarith [h.reserve,h.small]

theorem Window.ceil_upper (h : Window N e b) {a : ℝ} (ha : 0≤a) :
    (⌈N^a⌉₊:ℝ) ≤ N^(a+e/10000) := by
  rw [rpow_add h.positive]
  have hb := Nat.ceil_lt_add_one (rpow_nonneg h.positive.le a)
  have hc := one_le_rpow h.one.le ha
  exact hb.le.trans (by nlinarith [h.rounding])

theorem Window.floor_lower (h : Window N e b) {a : ℝ} (ha : e≤a) :
    N^(a-e) ≤ (⌊N^a⌋₊:ℝ) := by
  have hb := Nat.lt_floor_add_one (N^a)
  have hc := one_le_rpow h.one.le (sub_nonneg.mpr ha)
  have hg : N^(a-e)*N^e = N^a := by rw [← rpow_add h.positive,sub_add_cancel]
  nlinarith [h.large]

end Turaudit.Boards
