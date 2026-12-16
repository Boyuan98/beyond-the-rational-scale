module

public import Audit.CycleScore

/-! Summing along any row band costs one logarithmic factor. Cancel the common fifth power to obtain a direct inequality on path weights. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.CycleGroup
open Finset SimpleGraph Rect High Pairing
open scoped Classical
variable {W : Type*} [Fintype W] {H : Reln W} {J : SimpleGraph W}
    {x y i c : W} {p q : W × W} {a d j K : ℕ}
variable {M P : ℕ}

theorem slot_band (h : (p,q) ∈ slots H a) :
    q ∈ band (rev H) (idx (rev H) q) := by
  obtain ⟨_,_,h₁,h₂,h₃,_⟩ := mem_slot.mp h
  exact mem_band.mpr ⟨card_pos.mpr ⟨p.1,(in_code _).mpr ⟨h₁,h₂,h₃⟩⟩,rfl⟩

theorem one_column (H : Reln W) (a : ℕ) :
    ∃ d : ℕ, (slots H a).card ≤ bins (Fintype.card W)*(group H a d).card := by
  let f := fun t : Square W => idx (rev H) t.2
  have ht : ∀ t ∈ slots H a, f t ∈ range (bins (Fintype.card W)) :=
    fun _ he => band_index (slot_band he)
  obtain ⟨d,_,hd⟩ := FinCount.average ht ⟨0,mem_range.mpr (Nat.succ_pos _)⟩
  rw [card_range] at hd
  refine ⟨d,hd.trans (Nat.mul_le_mul_left _ (card_le_card ?_))⟩
  intro t hx
  obtain ⟨he,rfl⟩ := FinCount.mem.mp hx
  exact mem_filter.mpr ⟨he,slot_band he⟩

theorem Dominates.charge (h : Dominates H M P) (ha : 0<a) :
    wall a^7 * (weight H a)^12 * P^5 ≤ (4*bins (Fintype.card W)*M)^12 := by
  obtain ⟨j,hj⟩ := one_column H a
  have hh := (lower_cycles H ha).trans (Nat.mul_le_mul_left 4 hj)
  have hc := Nat.mul_le_mul_right (P^5) (Nat.pow_le_pow_left hh 12)
  apply le_of_mul_le_mul_right _ (pow_pos (wall_pos a) 5)
  calc
    _ = (wall a*weight H a)^12*P^5 := by ring
    _ ≤ _ := hc
    _ = (4*bins (Fintype.card W))^12*((group H a j).card^12*P^5) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (h a j)
    _ = _ := by ring

theorem First.occupied {I : Reln W} (h : First H I a d) (hj : 0<j) (hw : 0<weight H j) :
    (group I a d).Nonempty := by
  by_contra hn
  have hc := h.original.charge hj
  rw [not_nonempty_iff_eq_empty.mp hn,card_empty,mul_zero,zero_pow (by decide : 12≠0)] at hc
  have hh := wall_pos j
  have hd := wall_pos d
  exact (not_lt_of_ge hc) (by positivity)

end Turaudit.CycleGroup
