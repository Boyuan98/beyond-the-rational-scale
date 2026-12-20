module

public import Audit.AuxPrime
public import Audit.PrimeTransfer

/-! Ordinary prime windows with arbitrarily small additive logarithmic loss. Adapted from Audit.AuxPrime.choose_power. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Exact
open Real Filter Topology Aux
open scoped Classical

variable {l k r : ℕ} {T X : ℝ}
theorem precise_power (hk : 119 ≤ k) (p₀ : ℕ) (hT : 1 ≤ T) :
    ∀ᶠ l : ℕ in atTop, ∀ X : ℝ, (period k (32*l):ℝ)^2 ≤ T*X →
      ∃ r p : ℕ, GoodPower k p₀ (period k (32*l)) r p ∧
        X-1/T < (width k (32*l):ℝ)*log (p^r:ℕ) ∧
        (width k (32*l):ℝ)*log (p^r:ℕ) ≤ X := by
  let A := (scale k p₀+1)*T
  have ht : 0 < T := by linarith
  have hsc := scale_pos k p₀
  have hA : 0 < A := by unfold A; positivity
  have hwin := windows ordinary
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
  have htop : (B:ℝ) ≤ exp (scale k p₀*l) := by
    apply le_trans _ (env_exp k p₀ l)
    exact_mod_cast (hBenv.trans (Nat.pow_le_pow_right hZ (by decide : 5 ≤ 30)))
  let L := X/(B:ℝ)
  have hL : (l:ℝ)^3/A ≤ L := by
    have hh : (l:ℝ)^3/scale k p₀ ≤ T*L := by
      unfold L
      rw [← mul_div_assoc]
      exact target hk hl hr p₀ hrb hx
    unfold A
    rw [← div_div, div_le_iff₀ ht,mul_comm L]
    exact le_trans (div_le_div_of_nonneg_left (by positivity) hsc (by linarith)) hh
  have h₁ : 1 ≤ T*B := one_le_mul_of_one_le_of_one_le hT hpB
  have h₂ : T*B ≤ exp (A*l) := by
    calc
      _ ≤ exp T * exp (scale k p₀*l) :=
        mul_le_mul (by linarith [add_one_le_exp T]) htop hB0.le (exp_pos _).le
      _ ≤ exp (A*l) := by
        rw [← exp_add, exp_le_exp]
        have hh : (1:ℝ) ≤ l := by exact_mod_cast hl
        unfold A
        nlinarith [mul_nonneg (sub_nonneg.mpr hT) (mul_nonneg hsc.le (Nat.cast_nonneg (α:=ℝ) l)),
          mul_le_mul_of_nonneg_left hh ht.le]
  obtain ⟨p,hp,hlo,hhi⟩ := h L (T*(B:ℝ)) hL h₁ h₂
  have hx0 : A*l+1 ≤ L := (start_large hA hlA).trans hL
  have hu : 1/(T*(B:ℝ)) ≤ 1 := (div_le_iff₀ (by positivity)).mpr (by linarith)
  have hscA : scale k p₀ ≤ A := by unfold A;nlinarith
  have hlog : scale k p₀*l < log p := by
    linarith [mul_le_mul_of_nonneg_right hscA (Nat.cast_nonneg (α:=ℝ) l)]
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
  · rw [← div_lt_iff₀ hB0,sub_div,div_div]
    exact hlo
  exact (le_div_iff₀ hB0).mp hhi

end Turaudit.Exact
