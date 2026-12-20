module

public import Audit.CubicColour
public import Audit.CubicReserve

/-! A pointwise bound above each base triple. Below a fixed cutoff we pay for the whole neighbourhood. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Cubic
open Finset SimpleGraph Rect
open scoped Classical
variable {W P L : Type*} [Fintype W] [Fintype P] [Fintype L]
    {n K q : ℕ} {hn : R0.Legal n} {J : Reln W} {G : SimpleGraph W} {I : P → L → Prop}

def exceptional (hn : R0.Legal n) (G : SimpleGraph W) (K q : ℕ) (J : Reln W) (v : Tri W) :=
  (ordered (fibre (rev J) v)).filter fun p =>
    (fibre J p).card < q ∨ touches (block hn G K p) v

def remaining (hn : R0.Legal n) (G : SimpleGraph W) (K q : ℕ) (J : Reln W) (v : Tri W) :=
  (full (fibre (rev J) v)).filter fun p =>
    ¬Glue.Available (Glue.small hn) G K (vec p) ∧ q ≤ (fibre J p).card ∧
      ¬touches (block hn G K p) v

def cutoff (n b : ℕ) := redSize n (4*b)+8*b+96

theorem local_losses (v : Tri W) :
    let S := fibre (rev J) v
    (deficient (Glue.small hn) G K J q S).card ≤
      3*S.card^2 + (exceptional hn G K q J v).card + (remaining hn G K q J v).card := by
  intro S
  have hs : deficient (Glue.small hn) G K J q S ⊆
      (full S \ ordered S) ∪ exceptional hn G K q J v ∪ remaining hn G K q J v := by
    intro p hp
    obtain ⟨h,hb⟩ := mem_filter.mp hp
    by_cases hd : p ∈ ordered S
    · by_cases he : (fibre J p).card < q ∨ touches (block hn G K p) v
      · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hd,he⟩))
      · push Not at he
        exact mem_union_right _ (mem_filter.mpr ⟨h,hb.resolve_right he.1.not_gt,he⟩)
    · exact mem_union_left _ (mem_union_left _ (mem_sdiff.mpr ⟨h,hd⟩))
  have hc : (full S \ ordered S).card ≤ 3*S.card^2 := by
    rw [card_sdiff_of_subset (show ordered S ⊆ full S from filter_subset _ _),full_card,ordered_card]
    have := ordered_covers S.card
    omega
  exact ((card_le_card hs).trans (card_union_le _ _)).trans
    (Nat.add_le_add_right ((card_union_le _ _).trans (Nat.add_le_add_right hc _)) _)

theorem at_base (e : Glue.Edge I) (h : Inside G J)
    (hf : (Glue.final (Glue.triple (Glue.small hn)) I).Free G)
    (hq : demand n (4*Glue.avoidSize (Glue.small hn) I) ≤ q) (v : Tri W) :
    let b := Glue.avoidSize (Glue.small hn) I
    let S := fibre (rev J) v
    S.card^3 ≤ cutoff n b ^ 2 * S.card + 64*(exceptional hn G (4*b) q J v).card := by
  intro b S
  by_cases hs : S.card ≤ cutoff n b
  · rw [pow_succ]
    exact le_trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hs 2)) (Nat.le_add_right _ _)
  unfold cutoff at hs
  have hh := frequent_failure e h hf (S:=S) (q:=q)
    (by change 8*b<S.card;omega) (by unfold demand at hq;omega)
  obtain ⟨x,hx⟩ := card_pos.mp (show 0<S.card by omega)
  have hv := ((in_fibre _).mp hx).1
  have hu := sparse_unavailable (hn:=hn) (T:=remaining hn G (4*b) q J v) h hv hq
    (by change redSize n (4*b) ≤ S.card; omega) (filter_subset _ _)
    (fun _ hp => (mem_filter.mp hp).2)
  have hd : 96*S.card^2 ≤ S.card^3 := by
    rw [show S.card^3=S.card*S.card^2 by ring]
    exact Nat.mul_le_mul_right _ (by omega)
  have ht := local_losses (hn:=hn) (G:=G) (K:=4*b) (J:=J) (q:=q) v
  apply le_trans _ (Nat.le_add_left _ _)
  change S.card^3 ≤ 64*(exceptional hn G (4*b) q J v).card
  change 64*(remaining hn G (4*b) q J v).card < S.card^3 at hu
  change S.card^3 ≤ 16*(deficient (Glue.small hn) G (4*b) J q S).card at hh
  change (deficient (Glue.small hn) G (4*b) J q S).card ≤ 3*S.card^2 +
    (exceptional hn G (4*b) q J v).card + (remaining hn G (4*b) q J v).card at ht
  omega

end Turaudit.Cubic
