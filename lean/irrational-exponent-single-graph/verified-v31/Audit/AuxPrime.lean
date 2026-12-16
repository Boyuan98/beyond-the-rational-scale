module

public import Audit.AuxEnvelope

/-! Selecting an admissible prime power from the ordinary prime window. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Aux
open Real Filter

def GoodPower (k p₀ s r p : ℕ) :=
  0 < r ∧ p.Prime ∧ p^r ≡ 1 [MOD s] ∧ cutoff k p₀ (s*r) < p

variable {l k r : ℕ} {X : ℝ}

theorem target (hk : 119 ≤ k) (hl : 0 < l) (hr : 0 < r) (p₀ : ℕ)
    (hb : r*l^3 ≤ (C k).totient * period k (32*l))
    (hx : (period k (32*l):ℝ)^2 ≤ X) :
    (l:ℝ)^3/scale k p₀ ≤ X / ((r*width k (32*l):ℕ):ℝ) := by
  have hB : (0:ℝ) < ((r*width k (32*l):ℕ):ℝ) := by
    exact_mod_cast Nat.mul_pos hr (width_pos hk (by omega))
  have hw := (width_bounds hk (by omega : 0 < 32*l)).2
  have hh : l^3 * (r * width k (32*l)) ≤ 2*k*(C k).totient * period k (32*l)^2 := by
    calc
      _ = (r*l^3)*width k (32*l) := by ring
      _ ≤ _ := (Nat.mul_le_mul hb hw).trans (le_of_eq (by ring))
  rw [div_le_div_iff₀ (scale_pos k p₀) hB]
  have hs : 2*(k:ℝ)*(C k).totient ≤ scale k p₀ := le_add_of_nonneg_right (by positivity)
  calc
    _ ≤ 2*(k:ℝ)*(C k).totient * (period k (32*l):ℝ)^2 := by exact_mod_cast hh
    _ ≤ scale k p₀*X :=
      mul_le_mul hs hx (by positivity) (scale_pos k p₀).le
    _ = _ := mul_comm _ _

theorem start_large {A j : ℝ} (hA : 0 < A) (hj : A+1 ≤ j) :
    A*j+1 ≤ j^3/A := by
  have h : 1 ≤ j := by linarith
  have h1 : A^2+A ≤ j^2 := by nlinarith
  rw [le_div_iff₀ hA]
  nlinarith [mul_le_mul_of_nonneg_right h1 (by linarith : 0 ≤ j)]

theorem choose_power (hk : 119 ≤ k) (p₀ : ℕ) (hwin : OrdinaryWindows) :
    ∀ᶠ l : ℕ in atTop, ∀ X : ℝ, (period k (32*l):ℝ)^2 ≤ X →
      ∃ r p : ℕ, GoodPower k p₀ (period k (32*l)) r p ∧
        X-1 < (width k (32*l):ℝ)*log (p^r:ℕ) ∧
        (width k (32*l):ℝ)*log (p^r:ℕ) ≤ X := by
  let A := scale k p₀
  have hA := scale_pos k p₀
  filter_upwards [eventually_gt_atTop (0:ℕ),
    (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually (eventually_ge_atTop (A+1)),
    (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually (hwin A hA)] with l hl hlA h
  intro X hx
  obtain ⟨r,hr,hrb,hcong⟩ := automatic_degree hl (by omega : 0 < k)
  let j := 32*l
  let s := period k j
  let B := r*width k j
  let Z := base k p₀ ^ l
  have hZ : 0 < Z :=
    pow_pos ((show 0 < 2 by decide).trans_le (base_pos _ _)) _
  obtain ⟨_,_,hBenv,hcutenv⟩ := envelope hk hl hrb p₀
  have hpB : 1 ≤ (B:ℝ) := by
    exact_mod_cast (Nat.mul_pos hr (width_pos hk (by unfold j;omega : 0 < j)))
  have hB0 : 0 < (B:ℝ) := by linarith
  have htop : (B:ℝ) ≤ exp (A*l) := by
    apply le_trans _ (env_exp k p₀ l)
    exact_mod_cast (hBenv.trans (Nat.pow_le_pow_right hZ (by decide : 5 ≤ 30)))
  let L := X/(B:ℝ)
  have hL : (l:ℝ)^3/A ≤ L := target hk hl hr p₀ hrb hx
  obtain ⟨p,hp,hlo,hhi⟩ := h L B hL hpB htop
  have hx0 : A*l+1 ≤ L := (start_large hA hlA).trans hL
  have hu : 1/(B:ℝ) ≤ 1 := (div_le_iff₀ hB0).mpr (by linarith)
  have hlog : A*l < log p := by linarith
  have hcut : cutoff k p₀ (s*r) < p := by
    have hlp := (lt_log_iff_exp_lt (by exact_mod_cast hp.pos : (0:ℝ)<p)).mp hlog
    have hlt := (env_exp k p₀ l).trans_lt hlp
    exact hcutenv.trans_lt (by exact_mod_cast hlt)
  have hs : 0 < s := (by unfold j;omega : 0 < j).trans_le (period_ge (by omega : 0 < k) _)
  have hsp : s < p := by
    have h₁ := Nat.le_mul_of_pos_right s hr
    have h₂ := Nat.le_self_pow (by decide : 10 ≠ 0) (s*r)
    exact (h₁.trans (h₂.trans ((le_max_left _ _).trans (le_max_right _ _)))).trans_lt hcut
  have hcop : p.Coprime s := hp.coprime_iff_not_dvd.mpr
    (fun hd => hsp.not_ge (Nat.le_of_dvd hs hd))
  refine ⟨r,p,⟨hr,hp,hcong _ hcop,hcut⟩,?_⟩
  have he : (width k j:ℝ)*log (p^r:ℕ) = log p*(B:ℝ) := by
    rw [Nat.cast_pow,log_pow]
    unfold B
    push_cast
    ring
  rw [he]
  constructor
  · rw [← div_lt_iff₀ hB0,sub_div]
    exact hlo
  exact (le_div_iff₀ hB0).mp hhi

end Turaudit.Aux
