module

public import Audit.TableFlag

/-! Remove every repeated or heavy pair from the ordered triple. The frame axis assignment has at most the cubic degree cost. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Boards
open SimpleGraph Finset Pairing Low FinCount
open scoped Classical
variable {W : Type*} [Fintype W] {G : SimpleGraph W} {D d q : ℕ}

def neat (G : SimpleGraph W) (q : ℕ) :=
  (fans G q).filter fun r => ∀ i j, i≠j → light G (r.2 i).2 (r.2 j).2

theorem neat_count (hd : ∀ x, G.degree x ≤ D) :
    (fans G q).card ≤ (neat G q).card + 9*((paths G 2).card*(Fintype.card W*D)) := by
  let S := (univ : Finset (Fin 3 × Fin 3))
  let F := fun r : Fin 3 × Fin 3 => flagged G q r.1 r.2
  have hs : fans G q ⊆ neat G q ∪ S.biUnion F := by
    intro r hr
    by_cases h : ∀ i j, i≠j → light G (r.2 i).2 (r.2 j).2
    · exact mem_union_left _ (mem_filter.mpr ⟨hr,h⟩)
    push Not at h
    obtain ⟨i,j,he,hh⟩ := h
    exact mem_union_right _ (mem_biUnion.mpr ⟨(i,j),mem_univ _,
      mem_filter.mpr ⟨hr,he,of_not_not hh⟩⟩)
  apply (card_le_card hs).trans
  apply (card_union_le _ _).trans
  apply Nat.add_le_add_left
  apply card_biUnion_le.trans
  have hS : S.card=9 := by simp [S]
  rw [← hS]
  exact sum_le_card_nsmul S _ _ (fun r _ => flag_bound hd r.1 r.2)

abbrev Axes (W : Type*) := W × (Fin 3 → W)
def axes (r : Fan W) : Axes W := (r.1.1,fun i => (r.2 i).1)
def frames (G : SimpleGraph W) := choices (univ : Finset W) fun v =>
  Fintype.piFinset fun _ : Fin 3 => G.neighborFinset v

theorem frame_mem {r : Fan W} (hr : r ∈ neat G q) : axes r ∈ frames G :=
  mem_choices.mpr ⟨mem_univ _,Fintype.mem_piFinset.mpr fun i =>
    (G.mem_neighborFinset _ _).mpr (fan_mem.mp (mem_filter.mp hr).1 i).base⟩

theorem frame_count (hd : ∀ x, G.degree x ≤ D) :
    (frames G).card ≤ Fintype.card W * D^3 := by
  rw [← card_univ]
  apply choices_le
  intro v _
  rw [Fintype.card_piFinset_const,card_neighborFinset_eq_degree]
  exact Nat.pow_le_pow_left (hd v) _

end Turaudit.Boards
