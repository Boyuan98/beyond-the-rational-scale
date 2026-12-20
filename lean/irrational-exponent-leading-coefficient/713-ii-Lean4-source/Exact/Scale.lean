module

public import Exact.Opt
public import Audit.Scale

/-! Uniform quantitative scales for extracting a region at density u and for comparing two regions. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Exact
open Real Filter Topology
open scoped Classical

set_option exponentiation.threshold 50000
variable {a b t u d q h : ℝ} {k n : ℕ}

theorem dominates (t : ℝ) (hu : 0<u) (hab : a<b) :
    ∀ᶠ n : ℕ in atTop, t*(n:ℝ)^a < u*(n:ℝ)^b := by
  have hc := (tendsto_rpow_atTop (sub_pos.mpr hab)).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [eventually_gt_atTop 0,hc.eventually (eventually_gt_atTop (t/u))] with n hn hh
  have hn' : (0:ℝ)<n := by positivity
  change t/u < (n:ℝ)^(b-a) at hh
  rw [Real.rpow_sub hn',div_lt_div_iff₀ hu (by positivity)] at hh
  rwa [mul_comm u]

def mass (k n : ℕ) := (n:ℝ)^alpha k
def degree (k n : ℕ) := (n:ℝ)^(alpha k-1)
def fieldMax (k n : ℕ) (u : ℝ) := 2/u*(n:ℝ)^(2-alpha k)
def fraction (k : ℕ) (u : ℝ) := u/2*(u/2)^(1/nu k)

theorem mass_pos (k : ℕ) (hn : 0<n) : 0<mass k n := by unfold mass;positivity
theorem degree_pos (k : ℕ) (hn : 0<n) : 0<degree k n := by unfold degree;positivity
theorem fraction_pos (k : ℕ) (hu : 0<u) : 0<fraction k u := by unfold fraction;positivity
theorem prod_degree (k : ℕ) (hn : 0<n) : (n:ℝ)*degree k n = mass k n := by
  unfold mass degree
  conv_lhs => lhs;rw [← rpow_one (n:ℝ)]
  rw [← rpow_add (by positivity : (0:ℝ)<n)]
  ring_nf

theorem fieldMax_mul (k : ℕ) (hn : 0<n) (hu : 0<u) :
    fieldMax k n u * (u*degree k n) = 2*n := by
  unfold fieldMax degree
  rw [mul_mul_mul_comm,div_mul_cancel₀ _ hu.ne',← rpow_add (by positivity : (0:ℝ)<n),
    show 2-alpha k+(alpha k-1)=1 by ring,rpow_one]

theorem min_degree (hk : 10^40<k) (hu : 0<u) :
    ∀ᶠ n : ℕ in atTop, (n:ℝ)^minPower k ≤ u*degree k n := by
  filter_upwards [dominates 1 hu (scale_exponents hk).2.2.1] with n hh
  simpa [degree] using hh.le

theorem rich_power (hk : 10^40<k) (hu : 0<u) (q₀ : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ q : ℝ, (n:ℝ)^(0.49:ℝ) ≤ q → q ≤ fieldMax k n u →
      (q₀:ℝ)≤q ∧ q^(beta k)+1≤u*degree k n/2 ∧
        q^(1+beta k)≤u*degree k n*q/2 := by
  obtain ⟨ha,hb⟩ := alpha_bounds (show 119≤k by omega)
  obtain ⟨hβ,hβν,_,_,heq⟩ := scale_exponents hk
  have hgap : (2-alpha k)*beta k < alpha k-1 :=
    (mul_lt_mul_of_pos_left hβν (by linarith : 0<2-alpha k)).trans_eq heq
  have hv : 0<u/4 := by positivity
  have hc := (tendsto_rpow_atTop (by norm_num : (0:ℝ)<0.49)).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [eventually_gt_atTop 0,dominates ((2/u)^beta k) hv hgap,
    dominates 1 hv (by linarith : 0<alpha k-1),hc.eventually (eventually_ge_atTop (q₀:ℝ))]
      with n hn h₁ h₂ h₃
  intro q hl hh
  have hq : 0<q := lt_of_lt_of_le (by positivity) hl
  have hp := rpow_le_rpow hq.le hh hβ.le
  unfold fieldMax at hp
  rw [mul_rpow (by positivity) (by positivity),← rpow_mul (by positivity : (0:ℝ)≤n)] at hp
  rw [rpow_zero,one_mul] at h₂
  have ht : q^beta k+1≤u*degree k n/2 := by unfold degree;linarith
  refine ⟨le_trans h₃ hl,ht,?_⟩
  rw [rpow_add hq,rpow_one]
  nlinarith [mul_le_mul_of_nonneg_left (show q^beta k≤u*degree k n/2 by linarith) hq.le]

theorem linear (hk : 10^40<k) (hu : 0<u) (hn : 0<n) (hq : 0<q)
    (hl : u*degree k n*q/2 ≤ q^(den k (xi k)/k)) :
    fraction k u*n ≤ u*degree k n*q/2 := by
  obtain ⟨hν,hD,_⟩ := normalise (show 119≤k by omega)
  rw [← hD,rpow_add hq,rpow_one] at hl
  have h₀ : u*degree k n/2 ≤ q^nu k :=
    (mul_le_mul_iff_right₀ hq).mp (by linarith)
  have heq := (scale_exponents hk).2.2.2.2
  have hg : (u/2)^(1/nu k)*(n:ℝ)^(2-alpha k) ≤ q := by
    apply (Real.rpow_le_rpow_iff (by positivity) hq.le hν).mp
    rw [mul_rpow (by positivity) (by positivity),←rpow_mul (by positivity : 0≤u/2),
      ←rpow_mul (by positivity : (0:ℝ)≤n),heq,div_mul_cancel₀ _ hν.ne',rpow_one]
    unfold degree at h₀
    linarith
  have hh := mul_le_mul_of_nonneg_left hg (mul_pos hu (degree_pos k hn)).le
  unfold degree at hh
  rw [mul_mul_mul_comm,←rpow_add (by positivity : (0:ℝ)<n),show alpha k-1+(2-alpha k)=1 by ring,rpow_one] at hh
  unfold fraction degree
  linarith

end Turaudit.Exact
