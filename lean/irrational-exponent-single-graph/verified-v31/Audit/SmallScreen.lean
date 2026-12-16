module

public import Audit.SmallPoles

/-! Discard small supports at each of the two incident pairs, then small ordered intersections. The frequency tests use the unscreened sets. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Small
open Finset SimpleGraph Pairing Filter PowScale Real Topology
open scoped Classical
variable {E U V : Type*} {S T : Finset E} {x : E → U} {y : E → V} {H D K : ℕ}

def high (S : Finset E) (x : E → U) (K : ℕ) :=
  S.filter (fun e => K≤(FinCount.slice S x (x e)).card)

theorem high_many (S : Finset E) (x : E → U) (K : ℕ) : Many (high S x K) x K := by
  intro e he
  apply (mem_filter.mp he).2.trans
  apply card_le_card
  intro t ht
  obtain ⟨ht,hx⟩ := FinCount.mem.mp ht
  exact FinCount.mem.mpr ⟨mem_filter.mpr ⟨ht,by rw [hx];exact (mem_filter.mp he).2⟩,hx⟩

theorem high_loss (S : Finset E) (x : E → U) (K : ℕ) :
    S.card ≤ (high S x K).card+(locations S x).card*K := by
  have hs : high S x K ⊆ S := filter_subset _ _
  have h₁ : Few (S \ high S x K) x K := by
    apply Few.of_used
    intro e he
    obtain ⟨he,hh⟩ := mem_sdiff.mp he
    have hu : (FinCount.slice S x (x e)).card ≤ K :=
      le_of_not_ge fun hx => hh (mem_filter.mpr ⟨he,hx⟩)
    exact le_trans (card_le_card (fun t ht => FinCount.mem.mpr
      ⟨(mem_sdiff.mp (FinCount.mem.mp ht).1).1,(FinCount.mem.mp ht).2⟩)) hu
  have h₂ := h₁.size.trans (Nat.mul_le_mul_right _
    (card_le_card (loc_mono x (sdiff_subset (s:=S) (t:=high S x K)))))
  have h₃ := card_sdiff_add_card_eq_card hs
  omega

section
variable {W : Type*}

def screen (L : Finset (Single W)) (K : ℕ) :=
  high L (joint false) K ∩ high L (joint true) K

theorem mem_screen {L : Finset (Single W)} {t : Single W} :
    t ∈ screen L K ↔ t ∈ L ∧ supported L K t := by
  simp only [screen,mem_inter,high,mem_filter,supported]
  constructor
  · rintro ⟨⟨ht,h₀⟩,_,h₁⟩
    exact ⟨ht,by rintro (_|_);exact h₀;exact h₁⟩
  · rintro ⟨ht,h⟩
    exact ⟨⟨ht,h false⟩,ht,h true⟩

theorem screen_count (L : Finset (Single W)) (K : ℕ) :
    L.card ≤ (screen L K).card +
      ((locations L (joint false)).card+(locations L (joint true)).card)*K := by
  let A := high L (joint false) K
  let B := high L (joint true) K
  have hu : A ∪ B ⊆ L := union_subset (filter_subset _ _) (filter_subset _ _)
  have h₀ := high_loss L (joint false) K
  have h₁ := high_loss L (joint true) K
  have h₂ := card_union_add_card_inter A B
  have h₃ := card_le_card hu
  change L.card ≤ (A ∩ B).card + _
  rw [add_mul]
  change L.card ≤ A.card + _ at h₀
  change L.card ≤ B.card + _ at h₁
  omega
end

end Turaudit.Small
