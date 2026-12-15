import KWZ.ShortConnect
import KWZ.Flex

/-! # From the four-step test to odd order -/
namespace KWZ.Short
open SimpleGraph Finset Uniform Stability Equiv
open KWZ.Extract (covered)
noncomputable section
variable {X : Type} [Fintype X] [Nonempty X] {G : SimpleGraph X} {ε : ℝ} {L : ℕ}

lemma Ready.pairs_test (h : Ready G ε) {p : X × X → Prop}
    (hp : ∀ x, covered G x → p x) {m : ℕ} (hm : (m:ℝ) * (26886*ε) ≤ 1) :
    m * err p ≤ (Fintype.card X)^2 := by
  have ht : rate (fun x => ¬p x) ≤ 26886*ε :=
    (rate_le (q := fun x => ¬covered G x) (fun x hx => mt (hp x) hx)).trans h.holes
  have he := rate_err (p := p) m ((mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg m)).trans hm)
  rwa [Fintype.card_prod,← sq] at he

theorem approach_order (hL : stretch ≤ L) (hn : units L ≤ Fintype.card X)
    (h : Ready G (tolerance L)) :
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
  have hd : (precision:ℝ)*(26886*tolerance L) ≤ 1 := by
    rw [tolerance,← mul_assoc,← mul_div_assoc,div_le_iff₀ (by positivity)]
    norm_num [precision]
    linarith only [show (1:ℝ) ≤ effort L from by exact_mod_cast he]
  have hs : (effort L:ℝ)*(26886*tolerance L) ≤ 1 := by
    rw [tolerance,← mul_assoc,← mul_div_assoc,div_le_iff₀ (by positivity)]
    linarith only [Nat.cast_nonneg (α := ℝ) (effort L)]
  have hr : (effort L:ℝ)*(220000*tolerance L) ≤ 1 := by
    rw [tolerance,← mul_assoc,← mul_div_assoc,div_le_iff₀ (by positivity)]
    linarith only [Nat.cast_nonneg (α := ℝ) (effort L)]
  have hx := Uniform.rate_err
    (p := experiment (Extract.rows G) (innerWord (Extract.rows G))) (effort L)
    ((mul_le_mul_of_nonneg_left h.test (Nat.cast_nonneg (effort L))).trans hr)
  simp only [Fintype.card_prod] at hx
  obtain ⟨u,t,hLt,hut,hsc,hs',hr'⟩ := flex_scales hL hn
  apply choose_nearest
  apply recovered_at_scale (T := Extract.rows G) (W := innerWord (Extract.rows G))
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
end KWZ.Short
