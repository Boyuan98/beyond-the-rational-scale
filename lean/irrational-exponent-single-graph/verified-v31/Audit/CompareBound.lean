module

public import Audit.CompareBundle

/-! The twelve triples of translator labels and the length-48 sum label have at most 2^192 Λ^169 w combined values. Preserve the actual finite codomain for counting collisions. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Compare
open Finset Catalog
open scoped Classical
variable {U Z I : Type} {f : Labels U Z} {b : Bool} {p q : U × U} {x y : U}
    {S : Finset (Atom U)} {n m k : ℕ} {w : World U} {P Q R : World U → Prop}
variable {o : U} {B : Finset U} {j : ℕ} {Λ : ℝ}
variable {V : Finset U} {c d : U}
variable [Fintype U] [Fintype Z]
open Real Boards

def H (Λ : ℝ) := (2:ℝ)^192*Λ^169

theorem tag_bound (Λ : ℝ) : size (Tag Λ) ≤ (stepBound Λ)^3 := by
  have h : 0≤stepBound Λ := mul_nonneg (by norm_num) (sq_nonneg _)
  have he : size (Tag Λ)=(size (Keys (stepBound Λ)))^3 := by
    unfold size Tag
    rw [Fintype.card_prod,Fintype.card_prod,Nat.cast_mul,Nat.cast_mul]
    ring
  rw [he]
  exact pow_le_pow_left₀ (Nat.cast_nonneg _) (key_bound h) 3

theorem bound (h : Scale f Λ) : size (Bundle U Λ) ≤ H Λ*size U := by
  have he : size (Bundle U Λ)=size (Tag Λ)^12*size (Keys (sumBound U Λ 48)) := by
    unfold size Bundle
    rw [Fintype.card_prod,Fintype.card_fun,slots_card,Nat.cast_mul,Nat.cast_pow]
  rw [he]
  have hu : 0 ≤ sumBound U Λ 48 := by
    have hp := h.pos
    have hl := h.positive
    unfold sumBound
    positivity
  refine (mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg _) (tag_bound Λ) 12)
    (key_bound hu) (Nat.cast_nonneg _) (by positivity)).trans_eq ?_
  unfold stepBound sumBound H
  ring

structure Packed (f : Labels U Z) (Λ : ℝ) (V : Finset U) (c : U) where
  B : Finset U
  o : U
  base : Base f Λ o B
  good : Good f Λ B c V
  shifts : Shifts f Λ B c V
  sums : Sums f Λ o B 48

theorem ready (h : Scale f Λ) :
    ∃ c V, Nonempty (Packed f Λ V c) := by
  obtain ⟨o,B,hb⟩ := h.base
  obtain ⟨c,V,hg⟩ := h.good hb
  obtain ⟨s⟩ := compress h hb 48
  exact ⟨c,V,⟨B,o,hb,hg,fun i => Classical.choice (translate h hg i),s⟩⟩

end Turaudit.Compare
