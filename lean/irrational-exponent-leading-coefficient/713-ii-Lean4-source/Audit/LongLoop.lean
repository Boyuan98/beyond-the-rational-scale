module

public import Audit.DartLoop
public import Audit.Powers

/-! A prescribed even subpower length diverging arbitrarily slowly.
The cutoff is uniform in the number of supported vertices. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Darts
open Finset Filter Real Topology PowScale
open scoped Classical

structure Length (b : Base) (m : ℕ → ℕ) : Prop where
  grows : Tendsto m atTop atTop
  slow : AtMost b (fun n => ((2*(m n+1):ℕ):ℝ)) 0

theorem long_enough {b : Base} {m : ℕ → ℕ} (h : Length b m)
    {δ s : ℝ} (hd : 0 < δ) (hs : 0 ≤ s) (p : ℝ) :
    ∀ᶠ n in atTop, ∀ M : ℕ, (M:ℝ) ≤ 2*b.N n^p →
      (2*((2*(m n+1):ℕ):ℝ)^2*(s*b.N n^(-δ)))^(m n+1)*(M:ℝ)<1 := by
  obtain ⟨k,hk⟩ := exists_nat_gt ((p+1)/(δ/2))
  have h' := (div_lt_iff₀ (show 0 < δ/2 by linarith)).mp hk
  have ht := ((constant b (2*s) (by positivity)).mul h.slow.sq).strict
    (c:=δ/2) (by linarith)
  filter_upwards [ht,b.large.eventually (eventually_gt_atTop 2),
    h.grows.eventually (eventually_ge_atTop k)] with n hl hn hm
  intro M hM
  have hn₁ : 1 < b.N n := by linarith
  have hn₀ : 0 < b.N n := by linarith
  have hp : (M:ℝ) ≤ b.N n^(p+1) := by
    rw [rpow_add hn₀,rpow_one,mul_comm]
    exact hM.trans (mul_le_mul_of_nonneg_right hn.le (rpow_nonneg hn₀.le _))
  have hx : 2*((2*(m n+1):ℕ):ℝ)^2*(s*b.N n^(-δ)) ≤ b.N n^(-δ/2) := by
    calc
      _ = 2*s*((2*(m n+1):ℕ):ℝ)^2*b.N n^(-δ) := by ring
      _ ≤ b.N n^(δ/2)*b.N n^(-δ) := mul_le_mul_of_nonneg_right hl (rpow_nonneg hn₀.le _)
      _ = _ := by rw [← rpow_add hn₀,show δ/2 + -δ = -δ/2 from by ring]
  apply lt_of_le_of_lt (mul_le_mul (pow_le_pow_left₀ (by positivity) hx (m n+1))
    hp (Nat.cast_nonneg M) (by positivity))
  rw [← Real.rpow_mul_natCast hn₀.le,← rpow_add hn₀]
  apply Real.rpow_lt_one_of_one_lt_of_neg hn₁
  have hm' : (k:ℝ) ≤ ((m n+1:ℕ):ℝ) := by exact_mod_cast Nat.le_succ_of_le hm
  linarith [mul_le_mul_of_nonneg_right hm' hd.le]

end Turaudit.Darts
