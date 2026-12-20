module

public import Audit.Progressions
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.GCongr

/-! From an ordinary quantitative prime number theorem to a short
logarithmic interval. No progression estimate is present in this route.
The quantitative PNT is a hypothesis, not a result of this file. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Aux
open Real Filter Finset

def OrdinaryPNT : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ᶠ L : ℝ in atTop,
    |thetaAP 1 1 (exp L) - exp L| ≤ exp L * exp (-(c * √L))

def OrdinaryWindows : Prop :=
  ∀ A : ℝ, 0 < A → ∀ᶠ j : ℝ in atTop, ∀ L B : ℝ,
    j^3/A ≤ L → 1 ≤ B → B ≤ exp (A*j) →
      ∃ p : ℕ, p.Prime ∧ L-1/B < log p ∧ log p ≤ L

theorem from_theta {y x : ℝ} (hy : 0 < y) (hyx : y ≤ x)
    (hgt : thetaAP 1 1 y < thetaAP 1 1 x) :
    ∃ p : ℕ, p.Prime ∧ y < (p:ℝ) ∧ (p:ℝ) ≤ x := by
  by_contra! hn
  apply hgt.ne
  unfold thetaAP
  apply Finset.sum_congr _ (fun _ _ => rfl)
  ext p
  have hx := hy.trans_le hyx
  simp only [mem_filter, mem_Ioc,Nat.le_floor_iff hy.le,Nat.le_floor_iff hx.le]
  constructor
  · rintro ⟨⟨hp0,hpy⟩,h1⟩
    exact ⟨⟨hp0,hpy.trans hyx⟩,h1⟩
  · rintro ⟨⟨hp0,hpx⟩,hpp,hpa⟩
    exact ⟨⟨hp0,le_of_not_gt (fun hh => (hn p hpp hh).not_ge hpx)⟩,hpp,hpa⟩

theorem theta_gap {L u : ℝ} (hu : 0 < u) (hu1 : u ≤ 1)
    (h₁ : |thetaAP 1 1 (exp (L-u)) - exp (L-u)| ≤ exp (L-u) * (u/4))
    (h₂ : |thetaAP 1 1 (exp L) - exp L| ≤ exp L * (u/4)) :
    ∃ p : ℕ, p.Prime ∧ L-u < log p ∧ log p ≤ L := by
  have hgt : thetaAP 1 1 (exp (L-u)) < thetaAP 1 1 (exp L) := by
    calc
      _ ≤ exp (L-u)*(1+u/4) := by linarith [(abs_le.mp h₁).2]
      _ < exp (L-u)*((1+u)*(1-u/4)) :=
        mul_lt_mul_of_pos_left (by nlinarith) (exp_pos _)
      _ ≤ exp (L-u)*(exp u*(1-u/4)) := by
        have hu' : 1+u ≤ exp u := by simpa only [add_comm] using add_one_le_exp u
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hu' (by linarith)) (exp_pos _).le
      _ = exp L*(1-u/4) := by rw [← mul_assoc,← exp_add,sub_add_cancel]
      _ ≤ _ := by linarith [(abs_le.mp h₂).1]
  obtain ⟨p,hp,hlo,hhi⟩ := from_theta (exp_pos _) (exp_le_exp.2 (by linarith)) hgt
  have hpr : (0:ℝ) < p := by exact_mod_cast hp.pos
  exact ⟨p,hp,(lt_log_iff_exp_lt hpr).mpr hlo,(log_le_iff_le_exp hpr).mpr hhi⟩

theorem decay {A c : ℝ} (hA : 0 < A) (hc : 0 < c) (D : ℝ) :
    ∀ᶠ j : ℝ in atTop, ∀ x : ℝ, j^3/A - 1 ≤ x →
      D ≤ x ∧ A*j+log 4 ≤ c*√x := by
  let K := (A+log 4)^2+c^2
  filter_upwards [eventually_ge_atTop (1:ℝ),eventually_ge_atTop ((K*A)/c^2),
    eventually_ge_atTop ((|D|+1)*A)] with j hj h1 h2
  intro x hx
  have hlog : 0 < log 4 := log_pos (by norm_num)
  have hj3 : j ≤ j^3 := by
    nlinarith [mul_le_mul_of_nonneg_right (show 1 ≤ j^2 by nlinarith) (show 0 ≤ j by linarith)]
  have hx0 : |D| ≤ x := by
    have h := (le_div_iff₀ hA).mpr (h2.trans hj3)
    linarith
  have hx' : 0 ≤ x := (abs_nonneg _).trans hx0
  refine ⟨(le_abs_self _).trans hx0,?_⟩
  have hb : K*j^2 ≤ c^2*(j^3/A) := by
    rw [← mul_div_assoc, le_div_iff₀ hA]
    rw [div_le_iff₀ (by positivity)] at h1
    linarith [mul_le_mul_of_nonneg_right h1 (sq_nonneg j)]
  have hres : ((A+log 4)*j)^2 ≤ (c*√x)^2 := by
    rw [mul_pow,mul_pow,sq_sqrt hx']
    have hm := mul_le_mul_of_nonneg_left hx (sq_nonneg c)
    have hj' := mul_le_mul_of_nonneg_left (show 1 ≤ j^2 by nlinarith) (sq_nonneg c)
    unfold K at hb
    linarith
  exact le_trans (by nlinarith : A*j+log 4 ≤ (A+log 4)*j)
    (le_of_sq_le_sq hres (by positivity))

theorem windows (hpnt : OrdinaryPNT) : OrdinaryWindows := by
  obtain ⟨c,hc,hh⟩ := hpnt
  obtain ⟨D,hD⟩ := eventually_atTop.mp hh
  intro A hA
  filter_upwards [decay hA hc D] with j hj
  intro L B hL hB hb
  have hb0 : 0 < B := by linarith
  have hu : 1/B ≤ 1 := (div_le_iff₀ hb0).mpr (by linarith)
  have hbound : ∀ x : ℝ, L-1/B ≤ x →
      |thetaAP 1 1 (exp x)-exp x| ≤ exp x*((1/B)/4) := by
    intro x hx
    obtain ⟨hd,hdec⟩ := hj x (by linarith)
    have hm : B*4 ≤ exp (c*√x) := by
      apply le_trans _ (exp_le_exp.mpr hdec)
      rw [exp_add,exp_log (by norm_num : (0:ℝ)<4)]
      exact mul_le_mul_of_nonneg_right hb (by norm_num)
    refine (hD x hd).trans (mul_le_mul_of_nonneg_left ?_ (exp_pos x).le)
    rw [exp_neg, ← one_div, show 1/B/4=1/(B*4) by ring]
    exact one_div_le_one_div_of_le (by positivity) hm
  exact theta_gap (by positivity) hu (hbound _ le_rfl)
    (hbound _ (sub_le_self _ (by positivity)))

end Turaudit.Aux
