module

public import Audit.RectAssembly

/-! Pass the finite scales to a sequence. Dyadic losses are subpower whenever the ambient size is polynomial. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Rect
open Real Filter PowScale
open scoped Classical
variable {b : Base} {u m B C : ℕ → ℕ} {a : ℝ}

theorem bin_limit (hu : AtMost b (fun i => u i) a) :
    AtMost b (fun i => bins (u i)) 0 := by
  apply nat_bound
  intro ε hε
  have hs : a < |a|+1 := by linarith [le_abs_self a]
  have hp : 0 < |a|+1 := by positivity
  have h₂ : 0 < log 2 := log_pos (by norm_num)
  have hh := (isLittleO_log_rpow_atTop hε).def
    (show 0 < log 2/(2*(|a|+1)) by positivity)
  filter_upwards [b.large.eventually hh,b.one,hu.strict hs,b.dominates hε 2] with i hl h1 hn h2
  have hp' : 0 < b.N i := by linarith
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (log_nonneg h1),
    abs_of_nonneg (rpow_nonneg hp'.le _)] at hl
  rw [zero_add,bins,Nat.cast_add,Nat.cast_one]
  by_cases hx : u i=0
  · simp [hx]
    linarith
  have h₀ := natLog_le_logb (u i) 2
  norm_num only [Nat.cast_ofNat] at h₀
  have hj := h₀.trans ((logb_le_logb (by norm_num : (1:ℝ)<2)
    (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hx)) (rpow_pos_of_pos hp' _)).mpr hn)
  rw [logb,log_rpow hp'] at hj
  have hh' : (|a|+1)*log (b.N i)/log 2 ≤ b.N i^ε/2 := by
    field_simp at hl ⊢
    linarith
  linarith

def smallError : ℝ := 1/10^9
theorem error_pos : 0 < smallError := by unfold smallError;norm_num

theorem budgets (hl : Darts.Length b m) (hu : AtMost b (fun i => u i) 2)
    (hb : AtMost b (fun i => ((4*B i+2:ℕ):ℝ)) 0)
    (hcol : AtMost b (fun i => ((8:ℝ)^(4*B i+7))^2) 0)
    (hc : AtMost b (fun i => C i) 0) :
    ∀ᶠ i in atTop, ∃ s : Scale, s.N = b.N i ∧ s.ε = smallError ∧ Budget s (u i) (B i) (C i) (m i) := by
  have ht := error_pos
  have hw := Darts.long_enough hl (by positivity : 0 < 2*smallError) (by norm_num : (0:ℝ) ≤ 3) 4
  filter_upwards [b.large.eventually (eventually_gt_atTop 1),b.dominates ht 100,
    (bin_limit hu).strict ht,hb.strict ht,hcol.strict ht,hc.strict ht,hw]
    with i hi hN hbin hB hcolour hC hw'
  refine ⟨⟨b.N i,smallError,hi,ht,le_rfl,hN.le⟩,rfl,rfl,
    ⟨⟨hbin⟩,⟨hB⟩,hcolour,⟨hC⟩,?_⟩⟩
  intro t ht
  have hp : 0 < b.N i := zero_lt_one.trans hi
  have he : b.N i^(-(2*smallError)) = 1/b.N i^(2*smallError) := by
    rw [rpow_neg hp.le,one_div]
  rw [he] at hw'
  exact hw' t ht

end Turaudit.Rect
