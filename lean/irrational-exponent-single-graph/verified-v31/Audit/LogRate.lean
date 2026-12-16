module

public import Audit.WeakCover

/-! Separation of the subsequence, logarithmic-limit and two-sided goals.
The subsequence proof uses only the special infinitude theorem for 1 mod q. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit
open Filter Real Topology

def rate (f : ℕ → ℝ) (n : ℕ) := log (f n) / log (n : ℝ)

theorem rate_tendsto {f : ℕ → ℝ} {a : ℝ} (h : WeakRate f a) :
    Tendsto (rate f) atTop (𝓝 a) := by
  have cut : ∀ ε : ℝ, 0 < ε →
      ∀ᶠ n : ℕ in atTop, a-ε ≤ rate f n ∧ rate f n ≤ a+ε := by
    intro ε hε
    filter_upwards [h ε hε,eventually_gt_atTop (1 : ℕ)] with n hn hn'
    have h1 : (1 : ℝ) < n := by exact_mod_cast hn'
    have h0 : (0 : ℝ) < n := by linarith
    have hl := Real.log_le_log (Real.rpow_pos_of_pos h0 _) hn.1
    have hu := Real.log_le_log ((Real.rpow_pos_of_pos h0 _).trans_le hn.1) hn.2
    rw [Real.log_rpow h0] at hl hu
    exact ⟨(le_div_iff₀ (log_pos h1)).2 hl,(div_le_iff₀ (log_pos h1)).2 hu⟩
  apply tendsto_order.mpr
  constructor
  · intro x hx
    filter_upwards [cut ((a-x)/2) (by linarith)] with n hn
    linarith [hn.1]
  · intro x hx
    filter_upwards [cut ((x-a)/2) (by linarith)] with n hn
    linarith [hn.2]

theorem theta_rate {f : ℕ → ℝ} {a : ℝ} (hl : Lower f a) (hu : Upper f a) :
    Tendsto (rate f) atTop (𝓝 a) := by
  apply rate_tendsto
  apply weak_of_losses _ hu
  intro δ hδ
  obtain ⟨c,hc,hh⟩ := hl
  refine ⟨c,hc,?_⟩
  filter_upwards [hh,eventually_ge_atTop (1 : ℕ)] with n hn hn'
  exact (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn' : (1 : ℝ) ≤ n)
      (sub_le_self a hδ.le)) hc.le).trans hn

theorem constant_absorbed {c a b : ℝ} (hc : 0 < c) (h : a < b) :
    ∀ᶠ n : ℕ in atTop, (n : ℝ)^a ≤ c * (n : ℝ)^b := by
  have hh := (tendsto_rpow_atTop (sub_pos.mpr h)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [hh.eventually (eventually_ge_atTop (1/c)),
    eventually_gt_atTop (0 : ℕ)] with n hn hn'
  have hp : (0 : ℝ) < n := by exact_mod_cast hn'
  change 1 / c ≤ (n : ℝ)^(b-a) at hn
  rw [Real.rpow_sub hp,le_div_iff₀ (by positivity),div_mul_eq_mul_div,
    one_mul,div_le_iff₀ hc,mul_comm] at hn
  exact hn

variable {V : Type*} {F : SimpleGraph V} {k J p₀ : ℕ} {c : ℝ}

theorem cofinal_rate (hk : 119 ≤ k) (hJ : 0 < J) (hc : 0 < c)
    (hb : Blocks (ex F) k J p₀ c) {a : ℝ} (ha : a < alpha k) :
    ∃ᶠ n in atTop, a < rate (ex F) n := by
  let d₀ := (alpha k - a)/2
  have hd : 0 < d₀ := by unfold d₀; linarith
  obtain ⟨j,hj,hgap⟩ := choose_fixed_index hk hJ hd
  have far : ∃ᶠ n : ℕ in atTop, (c / (4 : ℝ)^alphaJ k j) * (n : ℝ)^alphaJ k j ≤ ex F n :=
    frequently_atTop.mpr fun N => by
      obtain ⟨n,hn,hl⟩ := subsequence_at_index hk hJ hb hj N
      exact ⟨n,hn.le,hl⟩
  have hv := constant_absorbed (c := c / (4 : ℝ)^alphaJ k j) (by positivity) hgap
  apply ((far.and_eventually hv).and_eventually (eventually_gt_atTop (1 : ℕ))).mono
  intro n hn
  obtain ⟨⟨h1,h2⟩,h3⟩ := hn
  have hnr : (1 : ℝ) < n := by exact_mod_cast h3
  have hn0 : (0 : ℝ) < n := by linarith
  have hlt := Real.log_le_log (Real.rpow_pos_of_pos hn0 _) (h2.trans h1)
  rw [Real.log_rpow hn0] at hlt
  have hlow : alpha k - d₀ ≤ rate (ex F) n := (le_div_iff₀ (log_pos hnr)).2 hlt
  unfold d₀ at hlow
  linarith

theorem rate_upper {a b : ℝ} (ha : 0 < a) (hu : Upper (ex F) a) (hb : a < b) :
    ∀ᶠ n : ℕ in atTop, rate (ex F) n < b := by
  obtain ⟨D,hD,hup⟩ := hu
  have hem := constant_absorbed (c := D⁻¹) (a := a) (b := (a+b)/2)
    (by positivity) (by linarith)
  filter_upwards [hup,hem,eventually_gt_atTop (1 : ℕ)] with n hn hn' h1
  have hr : (1 : ℝ) < n := by exact_mod_cast h1
  have h0 : (0 : ℝ) < n := by linarith
  rw [inv_mul_eq_div,le_div_iff₀ hD,mul_comm] at hn'
  by_cases hzero : ex F n = 0
  · rw [rate,hzero,Real.log_zero,zero_div]; exact ha.trans hb
  have hp : 0 < ex F n := lt_of_le_of_ne (Nat.cast_nonneg _) (fun e => hzero e.symm)
  have hlog := Real.log_le_log hp (hn.trans hn')
  rw [Real.log_rpow h0] at hlog
  exact lt_of_le_of_lt ((div_le_iff₀ (log_pos hr)).mpr hlog) (by linarith)

theorem limsup_from_blocks (hk : 119 ≤ k) (hJ : 0 < J) (hc : 0 < c)
    (hb : Blocks (ex F) k J p₀ c) (hu : Upper (ex F) (alpha k)) :
    limsup (rate (ex F)) atTop = alpha k := by
  have hlo : ∀ᶠ n in atTop, 0 ≤ rate (ex F) n :=
    Eventually.of_forall fun n => div_nonneg (Real.log_natCast_nonneg _) (Real.log_natCast_nonneg _)
  have hco := (isBoundedUnder_of_eventually_ge hlo).isCoboundedUnder_le
  have ha : 0 < alpha k := by linarith [(alpha_bounds hk).1]
  have hhi := rate_upper ha hu (show alpha k < alpha k+1 by linarith)
  have hbd := isBoundedUnder_of_eventually_le (hhi.mono fun _ ht => ht.le)
  exact le_antisymm ((limsup_le_iff hco hbd).mpr fun _ => rate_upper ha hu)
    ((le_limsup_iff hco hbd).mpr fun _ => cofinal_rate hk hJ hc hb)

theorem no_rational_theta (hk : 119 ≤ k) (hJ : 0 < J) (hc : 0 < c)
    (hs : Shape F) (hm : ModelSupply F k J p₀ c) (hu : Upper (ex F) (alpha k)) (q : ℚ) :
    ¬ (Lower (ex F) q ∧ Upper (ex F) q) := by
  rintro ⟨hl,hq⟩
  have h := limsup_from_blocks hk hJ hc (blocks_of_model_supply hs hm) hu
  exact (alpha_irrational (show 0 < k by omega)).ne_rat q
    (h.symm.trans (theta_rate hl hq).limsup_eq)

end Turaudit
