import KWZ.Reverse

/-! # Direct averaged recovery using the completed rows of a four-step word -/
namespace KWZ.Stability
open Equiv Finset
noncomputable section
universe w
variable {X : Type w} [Fintype X] [Nonempty X] {T : X → Perm X} {L n t : ℕ}

theorem mean_association (hi : ∀ x y, T x (T x y) = y) :
    ∃ e, Fintype.card X^2*assocErrors (shifted T e) ≤
      2*Fintype.card X^3*symmetryErrors T + 2*err (experiment T T) := by
  obtain ⟨e,_,he⟩ := univ.exists_min_image (fun e => commErrors (shifted T e)) univ_nonempty
  have hm := sum_le_sum (s := univ) (fun i h => he i h)
  rw [sum_const,card_univ,smul_eq_mul] at hm
  have hb := (Nat.mul_le_mul_left _ hm).trans (PartialTable.total_reverse hi)
  have ha := assoc_le_comm (shifted T e)
  rw [shifted_symmetry] at ha
  exact ⟨e,by linarith only [Nat.mul_le_mul_left (Fintype.card X^2) ha,hb]⟩

lemma small_scales {b a s : ℕ} (hL : 1 ≤ L) (hn : L ≤ n)
    (hs : 40*L^3*s ≤ n^2) (hb : 40*L^3*b ≤ n^5)
    (ha : n^2*a ≤ 2*n^3*s+2*b) :
    s ≤ (n/L)^2 ∧ a ≤ (n/L)^3 := by
  let t := n/L
  have ht : L ≤ L*t := Nat.le_mul_of_pos_right _ (Nat.div_pos hn hL)
  have h₁ : n ≤ 2*L*t := by
    have h₂ := Nat.mod_add_div n L
    have h₃ := Nat.mod_lt n hL
    change n%L + L*t = n at h₂
    linarith only [ht,h₂,h₃]
  have hp : 0 < n := hL.trans hn
  constructor
  · apply Nat.le_of_mul_le_mul_left _ (show 0 < 4*L^2 by positivity)
    have h₂ : L^2 ≤ L^3 := Nat.pow_le_pow_right hL (by decide)
    change 4*L^2*s ≤ 4*L^2*t^2
    linarith only [hs,Nat.mul_le_mul_right s h₂,Nat.pow_le_pow_left h₁ 2,Nat.zero_le (L^3*s)]
  · have h₄ := Nat.mul_le_mul_left (40*L^3) ha
    have h₅ := Nat.mul_le_mul_left (2*n^3) hs
    have hv : 8*L^3*a ≤ n^3 := by
      apply Nat.le_of_mul_le_mul_left _ (show 0 < n^2 by positivity)
      linarith only [h₄,h₅,hb,Nat.zero_le (n^2*L^3*a)]
    apply Nat.le_of_mul_le_mul_left _ (show 0 < 8*L^3 by positivity)
    change 8*L^3*a ≤ 8*L^3*t^3
    linarith only [hv,Nat.pow_le_pow_left h₁ 3]

theorem direct_rows (hi : ∀ x y, T x (T x y) = y)
    (hL : 193 ≤ L) (hn : L ≤ Fintype.card X)
    (hs : 40*L^3*symmetryErrors T ≤ Fintype.card X^2)
    (he : 40*L^3*err (experiment T T) ≤ Fintype.card X^5) :
    ∃ e U, Rows (shifted T e) (3*(Fintype.card X/L)) U := by
  obtain ⟨e,ha⟩ := mean_association hi
  obtain ⟨h₁,h₂⟩ := small_scales (by omega : 1 ≤ L) hn hs he ha
  have ht : 192*(Fintype.card X/L) < Fintype.card X := by
    have hv := Nat.div_pos hn (by omega : 0 < L)
    exact (Nat.mul_lt_mul_of_pos_right (by omega : 192 < L) hv).trans_le (Nat.mul_div_le _ _)
  rw [← shifted_symmetry T e] at h₁
  exact ⟨e,select_rows ht h₁ h₂⟩

end
end KWZ.Stability
