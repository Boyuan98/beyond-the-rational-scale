module

public import Audit.Blocks

/-! A constant-factor covering argument with an explicit prime-distribution
input. Neither UniformWindow nor the supply of models is proved here. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit
open Filter Real

/-- An existence consequence of the short-interval progression estimate
used on lines 861–867. This definition by itself supplies no proof. -/
def ShortWindow : Prop :=
  ∀ᶠ L : ℝ in atTop, ∀ s : ℕ, 0 < s → (s : ℝ) ≤ L^2 →
    ∃ p : ℕ, Nat.Prime p ∧ p ≡ 1 [MOD s] ∧
      exp L * (1 - 1 / L^2) < (p : ℝ) ∧ (p : ℝ) ≤ exp L

theorem uniform_of_short (k : ℕ) (hsw : ShortWindow) : UniformWindow k := by
  filter_upwards [hsw,eventually_ge_atTop (2 * (k : ℝ) + 1)] with L hwin hL
  intro s hs hsk
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  have hLp : 0 < L := by linarith
  have hs' : (0 : ℝ) < s := by exact_mod_cast hs
  have hbox : (s : ℝ)+1 ≤ L^2 := by nlinarith
  obtain ⟨p,hp,hr,h1,h2⟩ := hwin s hs (by linarith)
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp.pos
  refine ⟨p,hp,hr,(Real.lt_log_iff_exp_lt hp').2 ?_, (Real.log_le_iff_le_exp hp').2 h2⟩
  apply lt_of_le_of_lt _ h1
  rw [sub_eq_add_neg,Real.exp_add]
  apply mul_le_mul_of_nonneg_left _ (exp_pos L).le
  calc
    _ = 1 / exp (1 / (s : ℝ)) := by rw [Real.exp_neg,one_div (exp _)]
    _ ≤ 1 / (1 / (s : ℝ) + 1) := one_div_le_one_div_of_le (by positivity) (Real.add_one_le_exp _)
    _ = 1 - 1 / ((s : ℝ) + 1) := by field_simp; ring
    _ ≤ _ := sub_le_sub_left (one_div_le_one_div_of_le (by positivity) hbox) _

theorem target_scale {k j : ℕ} (hk : 119 ≤ k) (hj : 0 < j)
    {X : ℝ} (hx : (period k j : ℝ)^2 ≤ X) :
    (period k j : ℝ) ≤ 2*k*(X / width k j) := by
  have hw : (0 : ℝ) < width k j := by exact_mod_cast width_pos hk hj
  have hb : (width k j : ℝ) ≤ 2*k*(period k j : ℝ) :=
    by exact_mod_cast (width_bounds hk hj).2
  rw [← mul_div_assoc,le_div_iff₀ hw]
  calc
    _ ≤ (period k j : ℝ) * (2*k*(period k j : ℝ)) := by gcongr
    _ = 2*k*(period k j : ℝ)^2 := by ring
    _ ≤ _ := by gcongr

theorem sharp_loss {k j p n : ℕ} (hk : 119 ≤ k) (hj : 0 < j)
    (hx : budget n ≤ 36 * (period k j : ℝ)^2)
    (hw : budget n / (width k j : ℝ) - 1 / (period k j : ℝ) < log p) :
    log n * alpha k - log (size k j p : ℝ) * alphaJ k j ≤
      36 / xi k + log 4 * alpha k + 3 * k := by
  have hk' : 0 < k := by omega
  have hz := (xi_bounds hk').1
  have hp : (0 : ℝ) < period k j := by exact_mod_cast hj.trans_le (period_ge hk' j)
  have hb : (0 : ℝ) < width k j := by exact_mod_cast width_pos hk hj
  obtain ⟨ha,ha',hd,hd'⟩ := alphaJ_error hk hj
  have htop : (width k j : ℝ) ≤ 2*k*(period k j : ℝ) :=
    by exact_mod_cast (width_bounds hk hj).2
  have hsize : budget n - log (size k j p : ℝ) ≤ 2 * k := by
    have hd₁ : budget n < (log p + 1 / (period k j : ℝ)) * width k j :=
      (div_lt_iff₀ hb).mp (by linarith)
    have hd₂ : (width k j : ℝ) / (period k j : ℝ) ≤ 2*k := (div_le_iff₀ hp).mpr htop
    rw [block_log]
    rw [add_mul, one_div, inv_mul_eq_div] at hd₁
    linarith
  have herr : budget n * (alpha k - alphaJ k j) ≤ 36 / xi k := by
    calc
      _ ≤ 36 * (period k j : ℝ)^2 * (alpha k - alphaJ k j) :=
        mul_le_mul_of_nonneg_right hx hd.le
      _ ≤ 36 * (period k j : ℝ)^2 * (1/(xi k * (period k j : ℝ)^2)) :=
        mul_le_mul_of_nonneg_left hd' (by positivity)
      _ = _ := by field_simp
  have hround : (budget n - log (size k j p : ℝ)) * alphaJ k j ≤ 3*k := by
    calc
      _ ≤ 2*k*alphaJ k j := mul_le_mul_of_nonneg_right hsize (by linarith)
      _ ≤ 2*k*(3/2 : ℝ) := mul_le_mul_of_nonneg_left ha'.le (by positivity)
      _ = _ := by ring
  unfold budget at herr hround
  linarith

theorem lower_sharp {f : ℕ → ℝ} {k J p₀ : ℕ} {c : ℝ}
    (hk : 119 ≤ k) (hJ : 0 < J) (hc : 0 < c)
    (hb : Blocks f k J p₀ c) (hw : UniformWindow k) : Lower f (alpha k) := by
  have hk' : 0 < k := by omega
  have hkp : (0 : ℝ) < k := by exact_mod_cast hk'
  obtain ⟨L₀,hL₀⟩ := eventually_atTop.mp (good_window hw p₀)
  let R : ℝ := 36 / xi k + log 4 * alpha k + 3 * k
  apply lower_of_log_loss (R := R) hc hb
  have hx := Real.tendsto_sqrt_atTop.comp budget_tendsto
  filter_upwards [hx.eventually (eventually_ge_atTop (period k J : ℝ)),
    hx.eventually (eventually_ge_atTop (12*(k : ℝ)*L₀)),
    budget_tendsto.eventually (eventually_ge_atTop (0 : ℝ)),
    eventually_gt_atTop (0 : ℕ)] with n h1 h2 h3 hn
  let x := Real.sqrt (budget n)
  change ↑(period k J) ≤ x at h1
  change 12*(k : ℝ)*L₀ ≤ x at h2
  have he : x^2 = budget n := Real.sq_sqrt h3
  obtain ⟨j,hj,hx₁,hx₂⟩ := choose_period hk' hJ x h1
  have hj' := hJ.trans_le hj
  have hs := hj'.trans_le (period_ge hk' _)
  have hsp : (0 : ℝ) < period k j := by exact_mod_cast hs
  have hb' : (0 : ℝ) < width k j := by exact_mod_cast width_pos hk hj'
  have hl : (period k j : ℝ)^2 ≤ budget n := by nlinarith
  have hu : budget n ≤ 36 * (period k j : ℝ)^2 := by nlinarith
  have hscale := target_scale hk hj' hl
  have hmin : L₀ ≤ budget n / (width k j : ℝ) := by
    apply le_of_mul_le_mul_left _ (show (0:ℝ) < 2*k by positivity)
    linarith
  obtain ⟨p,hp,hlo,hhi⟩ := hL₀ _ hmin (period k j) hs hscale
  have hfit : (width k j : ℝ)*log p ≤ budget n := by
    rw [mul_comm]
    exact (le_div_iff₀ hb').mp hhi
  exact ⟨j,p,hj,hp,fits hp.1.pos hn hfit,sharp_loss hk hj' hu hlo⟩

theorem sharp_from_models {m k J p₀ : ℕ} {F : SimpleGraph (Fin m)} {c : ℝ}
    (hk : 119 ≤ k) (hJ : 0 < J) (hc : 0 < c)
    (hs : Shape F) (hm : ModelSupply F k J p₀ c)
    (hw : UniformWindow k) (hu : Upper (ex F) (alpha k)) : SharpAt k :=
  ⟨m,F,hs,lower_sharp hk hJ hc (blocks_of_model_supply hs hm) hw,hu⟩

end Turaudit
