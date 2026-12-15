import KWZ.RecoverOrder

/-! # Choosing the accuracy in the finite stability test -/
namespace KWZ.Stability
open Equiv Finset SimpleGraph
noncomputable section

variable {L n : ℕ}

def units (L : ℕ) := 9*(2*L)^3
def effort (L : ℕ) := (2*units L)^3
def tolerance (L : ℕ) : ℝ := 1 / (10^21 + 220000000 * (effort L:ℝ))

lemma tolerance_pos (L : ℕ) : 0 < tolerance L := by unfold tolerance; positivity
lemma tolerance_small (L : ℕ) : tolerance L ≤ 1 := by
  unfold tolerance
  rw [div_le_iff₀ (by positivity),one_mul]
  linarith only [Nat.cast_nonneg (α := ℝ) (effort L)]

lemma units_big (hL : stretch ≤ L) : L ≤ units L := by
  have hl : 1 ≤ 2*L := by unfold stretch at hL; omega
  have he := Nat.pow_le_pow_right hl (by decide : 1 ≤ 3)
  rw [pow_one] at he
  unfold units
  omega

lemma units_pos (hL : stretch ≤ L) : 0 < units L :=
  (lt_of_lt_of_le (by decide : 0 < stretch) hL).trans_le (units_big hL)

lemma div_enough {m : ℕ} (hm : 0 < m) (hn : m ≤ n) : n ≤ (2*m)*(n/m) := by
  have hh := Nat.mod_add_div n m
  have ht := Nat.mod_lt n hm
  have h₁ : m ≤ m*(n/m) := Nat.le_mul_of_pos_right m (Nat.div_pos hn hm)
  rw [mul_assoc]
  omega

lemma flex_scales (hL : stretch ≤ L) (hn : units L ≤ n) :
    ∃ u t : ℕ, L*t ≤ n ∧ u ≤ t ∧ 9*u*n^2 ≤ t^3 ∧
      n^2 ≤ effort L*u^2 ∧ n^4 ≤ effort L*(n*(u+1)*u^2) := by
  let t := n / L
  let u := n / units L
  have hl : 0 < L := lt_of_lt_of_le (by decide) hL
  have hp := units_pos hL
  have hu : units L * u ≤ n := Nat.mul_div_le n _
  have h₁ : n ≤ (2*L)*t := div_enough hl ((units_big hL).trans hn)
  have h₂ : n ≤ (2*units L)*u := div_enough hp hn
  refine ⟨u,t,Nat.mul_div_le n _,?_,?_,?_,?_⟩
  · exact Nat.div_le_div_left (units_big hL) hl
  · apply Nat.le_of_mul_le_mul_left _ (show 0 < (2*L)^3 by positivity)
    calc
      _ = (units L*u)*n^2 := by unfold units;ring
      _ ≤ n*n^2 := Nat.mul_le_mul_right _ hu
      _ = n^3 := by ring
      _ ≤ ((2*L)*t)^3 := Nat.pow_le_pow_left h₁ 3
      _ = _ := mul_pow _ _ _
  · have ha := Nat.pow_le_pow_left h₂ 2
    rw [mul_pow] at ha
    exact ha.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) (by decide)))
  · have ha := Nat.pow_le_pow_left h₂ 3
    rw [mul_pow] at ha
    have hb := Nat.mul_le_mul_left n ha
    unfold effort
    nlinarith only [hb,Nat.zero_le ((2*units L)^3*n*u^2)]

variable {X : Type} [Fintype X] [Nonempty X] {G : SimpleGraph X}

theorem approach_order (hL : stretch ≤ L) (hn : units L ≤ Fintype.card X)
    (h : Extract.Near G (tolerance L)) :
    Close L (Fintype.card X) (peak (nearest (Fintype.card X))) := by
  classical
  have hp := units_pos hL
  have he : 0 < effort L := by unfold effort; positivity
  have h₀ : 1000000 ≤ Fintype.card X :=
    (show 1000000 ≤ stretch by decide).trans (hL.trans ((units_big hL).trans hn))
  have ht : (precision:ℝ)*tolerance L ≤ 1 := by
    rw [tolerance,← mul_div_assoc,div_le_iff₀ (by positivity)]
    norm_num [precision]
    linarith only [Nat.cast_nonneg (α := ℝ) (effort L)]
  have hd : (precision:ℝ)*(1893120*tolerance L) ≤ 1 := by
    rw [tolerance,← mul_assoc,← mul_div_assoc,div_le_iff₀ (by positivity)]
    norm_num [precision]
    linarith only [show (1:ℝ) ≤ effort L from by exact_mod_cast he]
  have hs : (effort L:ℝ)*(1893120*tolerance L) ≤ 1 := by
    rw [tolerance,← mul_assoc,← mul_div_assoc,div_le_iff₀ (by positivity)]
    linarith only [Nat.cast_nonneg (α := ℝ) (effort L)]
  have hr : (effort L:ℝ)*(220000000*tolerance L) ≤ 1 := by
    rw [tolerance,← mul_assoc,← mul_div_assoc,div_le_iff₀ (by positivity)]
    linarith only
  have hx := Uniform.rate_err
    (p := experiment (Extract.rows G) (middleWord (Extract.rows G))) (effort L)
    ((mul_le_mul_of_nonneg_left h.test (Nat.cast_nonneg (effort L))).trans hr)
  simp only [Fintype.card_prod] at hx
  obtain ⟨u,t,hLt,hut,hsc,hs',hr'⟩ := flex_scales hL hn
  apply choose_nearest
  apply recovered_at_scale (T := Extract.rows G) (W := middleWord (Extract.rows G))
    hL hLt h₀ (h.degrees ht) _ (Extract.rows_invol G) Fintype.card_pos hut hsc
  · apply Nat.le_of_mul_le_mul_left _ he
    apply le_trans _ hs'
    exact h.pairs_test (fun _ => Extract.covered_symm) hs
  · apply Nat.le_of_mul_le_mul_left _ he
    apply hx.trans
    rw [mul_left_comm (effort L)]
    exact le_trans (le_of_eq (by ring)) (Nat.mul_le_mul_left _ hr')
  · apply h.pairs_test _ hd
    rintro ⟨x,y⟩ ⟨z,hz⟩
    exact Extract.Strong.dual hz

end
end KWZ.Stability
