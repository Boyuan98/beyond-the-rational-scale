module

public import Audit.PickRanges

/-! Dyadic bands on distinct pairs of a rectangular incidence table. Scales are deterministic integers, even for empty bands. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.CycleGroup
open Finset SimpleGraph Rect High Pairing
open scoped Classical
variable {W : Type*} [Fintype W] {H : Reln W} {J : SimpleGraph W}
    {x y i c : W} {p q : W × W} {a d j K : ℕ}

def wall (a : ℕ) := 2*2^a
def idx (H : Reln W) (p : W × W) := Nat.log 2 (code H p).card
def band (H : Reln W) (a : ℕ) := bucket univ (fun p => (code H p).card) a
def weight (H : Reln W) (a : ℕ) := ∑ p ∈ band H a, (code H p).card
def slots (H : Reln W) (a : ℕ) : Finset (Square W) :=
  choices (band H a) fun p => (code H p).offDiag
def group (H : Reln W) (a d : ℕ) :=
  (slots H a).filter fun t => t.2 ∈ band (rev H) d

theorem wall_pos (a : ℕ) : 0<wall a := by unfold wall; positivity

theorem wall_mono (h : a≤d) : wall a ≤ wall d := by
  unfold wall
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) h)

theorem mem_band : p ∈ band H a ↔ 0 < (code H p).card ∧ idx H p=a := by
  simp [band,bucket,idx]

theorem band_range (h : p ∈ band H a) :
    (code H p).card ≤ wall a ∧ wall a ≤ 2*(code H p).card := by
  obtain ⟨hp,he⟩ := mem_band.mp h
  rw [← he]
  have hs := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (code H p).card
  rw [pow_succ'] at hs
  exact ⟨hs.le,Nat.mul_le_mul_left _ (Nat.pow_log_le_self _ hp.ne')⟩

theorem band_ne (h : (x,y) ∈ band H a) : x≠y := by
  obtain ⟨z,hz⟩ := card_pos.mp (mem_band.mp h).1
  exact ((in_code H).mp hz).1

theorem swap_pair : code H (x,y)=code H (y,x) := by
  ext z
  rw [in_code,in_code,ne_comm]
  tauto

theorem swap_band (h : (x,y) ∈ band H a) : (y,x) ∈ band H a := by
  rw [mem_band] at h ⊢
  unfold idx
  rw [swap_pair]
  exact h

theorem mem_slot : (p,q) ∈ slots H a ↔ p ∈ band H a ∧ quad H p q := by
  rcases p with ⟨x,y⟩
  rcases q with ⟨i,c⟩
  rw [slots,mem_choices,mem_offDiag,in_code,in_code]
  unfold quad
  tauto

theorem mem_group : (p,q) ∈ group H a d ↔ p ∈ band H a ∧ q ∈ band (rev H) d ∧ quad H p q := by
  rw [group,mem_filter,mem_slot]
  tauto

theorem dual : (p,q) ∈ group H a d ↔ (q,p) ∈ group (rev H) d a := by
  rw [mem_group,mem_group,rev_rev]
  unfold quad
  unfold rev
  tauto

theorem dual_card (H : Reln W) (a d : ℕ) :
    (group H a d).card=(group (rev H) d a).card := by
  apply card_bij' (fun t _ => t.swap) (fun t _ => t.swap)
  · intros; rfl
  · intros; rfl
  · exact fun _ ht => dual.mp ht
  · exact fun _ ht => dual.mpr ht

end Turaudit.CycleGroup
