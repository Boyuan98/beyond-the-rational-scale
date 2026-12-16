module

public import Audit.MatchLatin

/-! The four-walk sampling argument with an average edge count. Right and left sets have the same size. There is no minimum degree hypothesis. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Matching
open Finset Pairing Transport
open scoped Classical
open Boards
variable {P V W : Type*} {K : ℕ} {U : P → Finset (Spell W)} {E : Finset P}
    {x y z a b : P} {S : Finset W} {w u v t : Spell W} {H L R : ℝ}
variable {B : ℝ}

theorem sample_count {A : Latin P} {r t : ℕ} (ha : A.left=E)
    (hd : E.card*(E.card*r^2 + 32*(E.card^2*t)) < (choices E A.support).card^2) :
    ∃ I ⊆ E, r ≤ I.card ∧ 32*(A.poor I t).card ≤ I.card^2 := by
  by_contra! hh
  have he (a : P) : (A.neigh E a).card^2 ≤
      r^2 + 32*(A.poor (A.neigh E a) t).card := by
    by_cases ha : r ≤ (A.neigh E a).card
    · have hl := hh (A.neigh E a) (filter_subset _ _) ha
      omega
    have ht := Nat.pow_le_pow_left (not_le.mp ha).le 2
    omega
  have hs := sum_le_sum (s:=A.left) (fun a _ => he a)
  rw [sum_add_distrib,sum_const,smul_eq_mul,← mul_sum] at hs
  rw [card_choices,← A.incidence_sum] at hd
  have hc : (∑ a ∈ A.left, (A.neigh E a).card)^2 ≤
      A.left.card * ∑ a ∈ A.left, (A.neigh E a).card^2 := sq_sum_le_card_mul_sum_sq
  have hf := Nat.mul_le_mul_left A.left.card (hs.trans
    (Nat.add_le_add_left (Nat.mul_le_mul_left _ (A.bad_sum E t)) _))
  rw [ha] at hc hf hd
  exact hd.not_ge (hc.trans hf)

theorem room_sq {d r t j : ℝ} (hd : 0≤d) (hr : 0≤r)
    (hj : 0<j) (h₁ : 4*d*r ≤ j) (h₂ : 64*d^3*t ≤ j^2) :
    d*(d*r^2+32*(d^2*t)) < j^2 := by
  have he := pow_le_pow_left₀ (by positivity) h₁ 2
  nlinarith only [he,h₂,pow_pos hj 2]

end Turaudit.Matching
