module

public import Audit.RouteTwins

/-! A strict real inequality for two different translations with a common domain. No convexity over the integers is needed. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Routing
open Selector Finset Transport Matching Boards Real Filter
open scoped Classical
variable {V : Type*} {A Z S : Finset V} {E F Y : Finset (V × V)} {N θ : ℝ}
    {C : Comp V} {i : Bool} {D : Finset (Finset (V × V))} {U : Bool → V → V} {T : V → V}
    {x y z : V}
open Pairing FinCount

theorem twin_estimate [Fintype V] {b : ℝ} (h : Pack C i N θ E D) (hb : 0≤b)
    (hh : ∀ Y∈D, ∀ F∈D, Y≠F → ((dom Y ∩ dom F).card:ℝ) < b) :
    ((covered D).card:ℝ)^2 ≤ (Fintype.card V:ℝ) *
      ((D.card:ℝ)*Fintype.card V + (D.card:ℝ)^2*b) := by
  have he := sharing (S:=startsOf D) (f:=Prod.snd) (T:=univ) (fun _ _ => mem_univ _)
  rw [card_univ] at he
  have hd : (startsOf D).card ≤ D.card*Fintype.card V :=
    choices_le (T:=dom) (fun _ _ => card_le_univ _)
  have hc : (covered D).card^2 ≤ Fintype.card V *
      (D.card*Fintype.card V + (choices D.offDiag meetAt).card) :=
    (Nat.pow_le_pow_left (many_domain h) 2).trans
      (he.trans (Nat.mul_le_mul_left _ ((twin_bound D).trans (Nat.add_le_add_right hd _))))
  have hf (p) (hp : p ∈ D.offDiag) : ((meetAt p).card:ℝ) ≤ b := by
    obtain ⟨hx,hy,hd⟩ := mem_offDiag.mp hp
    exact (hh _ hx _ hy hd).le
  have hi : D.offDiag.card ≤ D.card^2 := by
    have := Count.offdiag_identity D
    omega
  have hg := (choice_le hf).trans (mul_le_mul_of_nonneg_right
    (show (D.offDiag.card:ℝ) ≤ (D.card:ℝ)^2 by exact_mod_cast hi) hb)
  apply le_trans _ (mul_le_mul_of_nonneg_left (add_le_add_right hg
    ((D.card:ℝ)*Fintype.card V)) (Nat.cast_nonneg _))
  exact_mod_cast hc

theorem domain [Fintype V] {b : ℝ} (h : Pack C i N θ E D) (hb : 0≤b)
    (he : (Fintype.card V:ℝ) * ((D.card:ℝ)*Fintype.card V + (D.card:ℝ)^2*b) <
      ((covered D).card:ℝ)^2) :
    ∃ Y∈D, ∃ F∈D, Y≠F ∧ b ≤ ((dom Y ∩ dom F).card:ℝ) := by
  by_contra! hh
  exact he.not_ge (twin_estimate h hb hh)

end Turaudit.Routing
