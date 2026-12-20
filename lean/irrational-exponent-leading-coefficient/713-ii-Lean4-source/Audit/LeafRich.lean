module

public import Audit.LeafPowers

/-! At least half the main lines retain three quarters of h neighbours in the point pool. Count the missed eligible incidences at once, before choosing any leaf certificates. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.LeafSupply
open SimpleGraph Finset Transport Boards Real Filter
open scoped Classical
open Pairing
variable {W : Type*} [Fintype W] {G : SimpleGraph W} {q K : ℕ} {s : UnitScale}
    {T : Tables s G q} {N h b₀ : ℝ} {A B P L F : Finset W} {x y z a b j : W}
variable {u v : Cell W} {e f : Leaf W} {J I : Finset (Leaf W)}

def strong (T : Tables s G q) (J : Finset (Leaf W)) (P : Finset W) (h : ℝ) :=
  J.filter fun e => 3*h/4 ≤ ((near G P (main T e)).card:ℝ)

theorem strong_iff : e∈strong T J P h ↔
    e∈J ∧ 3*h/4 ≤ ((near G P (main T e)).card:ℝ) := on_filter

theorem weak_cost (h₀ : Ambient G N h q) (he : e∈leaves T A a)
    (hf : ((near G P (main T e)).card:ℝ) < 3*h/4) :
    h/8 ≤ (((locations T e) \ P).card:ℝ) := by
  have hs : locations T e ⊆ (locations T e \ P) ∪ near G P (main T e) := by
    intro x hx
    by_cases hh : x∈P
    · exact mem_union_right _ (near_iff.mpr ⟨hh,(at_place.mp hx).onLine.symm⟩)
    · exact mem_union_left _ (mem_sdiff.mpr ⟨hx,hh⟩)
  have ht : ((locations T e).card:ℝ) ≤ ((locations T e \ P).card:ℝ)
      + ((near G P (main T e)).card:ℝ) := by
    exact_mod_cast (card_le_card hs).trans (card_union_le _ _)
  linarith only [ht,hf,h₀.locations he]

theorem strong_many (h₀ : Ambient G N h q)
    (hj : leafMin N ≤ ((leaves T A a).card:ℝ)) :
    richMin N ≤ ((strong T (leaves T A a) (points T (leaves T A a) (threshold N)) h).card:ℝ) := by
  let J := leaves T A a
  let P := points T J (threshold N)
  let M := strong T J P h
  let B := J \ M
  let F := fun e => locations T e \ P
  have hs : choices B F ⊆ choices J F := by
    rintro ⟨e,x⟩ he
    exact mem_choices.mpr ⟨(mem_sdiff.mp (mem_choices.mp he).1).1,(mem_choices.mp he).2⟩
  have hw (e) (he : e∈B) : h/8 ≤ ((F e).card:ℝ) := by
    obtain ⟨he,hf⟩ := mem_sdiff.mp he
    exact weak_cost h₀ he (lt_of_not_ge fun hh => hf (strong_iff.mpr ⟨he,hh⟩))
  have ht : 0≤threshold N := rpow_nonneg h₀.large.pos.le _
  have hl := (choice_ge hw).trans ((Nat.cast_le.mpr (card_le_card hs)).trans (point_loss T J ht))
  have hc := h₀.noise ((side_leaf h₀.large).trans hj)
  have hd : 2*(B.card:ℝ) ≤ (J.card:ℝ) := by
    apply (mul_le_mul_iff_left₀ h₀.pos).mp
    linarith only [hl,hc]
  have hu : (J.card:ℝ) ≤ (B.card:ℝ)+(M.card:ℝ) := by
    exact_mod_cast Nat.sub_le_iff_le_add.mp (le_card_sdiff M J)
  change richMin N ≤ (M.card:ℝ)
  linarith only [hu,hd,hj,leaf_room h₀.large]

end Turaudit.LeafSupply
