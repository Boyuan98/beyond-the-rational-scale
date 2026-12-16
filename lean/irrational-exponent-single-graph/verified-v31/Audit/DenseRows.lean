module

public import Audit.FibreCount

/-! Elementary box extraction. First keep columns with many neighbours, then choose fresh rows greedily. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Cubic
open Finset
open scoped Classical
variable {X Y : Type*} (A : Finset X) (B : Finset Y) (R : X → Y → Prop) (c : ℕ)
def colDeg (y : Y) := (A.filter fun x => R x y).card
def denseCols := B.filter fun y => A.card ≤ 2*c*colDeg A R y

theorem keep_dense (ha : 0 < A.card) (h : A.card*B.card ≤ c*∑ y ∈ B,colDeg A R y) :
    B.card ≤ 2*c*(denseCols A B R c).card := by
  let S := denseCols A B R c
  let T := B \ S
  have hs : S ⊆ B := filter_subset _ _
  have h₁ : (∑ y ∈ S, colDeg A R y) ≤ S.card*A.card :=
    sum_le_card_nsmul _ _ _ (fun _ _ => card_filter_le _ _)
  have h₂ : 2*c*(∑ y ∈ T,colDeg A R y) ≤ B.card*A.card := by
    rw [mul_sum]
    apply le_trans _ (Nat.mul_le_mul_right _ (show T.card ≤ B.card from card_le_card sdiff_subset))
    apply sum_le_card_nsmul
    intro y hy
    have hh := mem_sdiff.mp hy
    exact le_of_lt (lt_of_not_ge (fun he => hh.2 (mem_filter.mpr ⟨hh.1,he⟩)))
  have h₃ : (∑ y ∈ T,colDeg A R y)+(∑ y ∈ S,colDeg A R y) = ∑ y ∈ B,colDeg A R y :=
    sum_sdiff hs
  have h₄ := Nat.add_le_add h₂ (Nat.mul_le_mul_left (2*c) h₁)
  rw [← mul_add,h₃] at h₄
  apply Nat.le_of_mul_le_mul_right _ ha
  change B.card*A.card ≤ 2*c*S.card*A.card
  nlinarith

theorem column_loss (P : Finset X) (y : Y) :
    colDeg A R y ≤ colDeg (A \ P) R y + P.card := by
  have h : A.filter (fun x => R x y) ⊆ (A \ P).filter (fun x => R x y) ∪ P := by
    intro x hx
    obtain ⟨ha,hx⟩ := mem_filter.mp hx
    by_cases hp : x ∈ P
    · exact mem_union_right _ hp
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_sdiff.mpr ⟨ha,hp⟩,hx⟩)
  exact (card_le_card h).trans (card_union_le _ _)

theorem more_row {P : Finset X} (hc : 0 < c) (hp : 4*c*P.card < A.card)
    (h : ∀ y ∈ B, A.card ≤ 2*c*colDeg A R y) :
    ∃ x ∈ A \ P, B.card ≤ 4*c*(B.filter (R x)).card := by
  have hn : (A \ P).Nonempty := by
    have hi : P.card < A.card := lt_of_le_of_lt (Nat.le_mul_of_pos_left _ (by positivity)) hp
    exact card_pos.mp (lt_of_lt_of_le (Nat.sub_pos_of_lt hi) (le_card_sdiff P A))
  obtain ⟨x,hx,hmax⟩ := exists_max_image (A \ P) (fun x => (B.filter (R x)).card) hn
  refine ⟨x,hx,?_⟩
  have hl : B.card*A.card ≤ 4*c*∑ y ∈ B,colDeg (A \ P) R y := by
    rw [mul_sum,show B.card*A.card=∑ _ ∈ B,A.card by simp]
    apply sum_le_sum
    intro y hy
    nlinarith [h y hy,Nat.mul_le_mul_left (4*c) (column_loss A R P y)]
  unfold colDeg at hl
  rw [Count.exchange B (A \ P) R] at hl
  have hu := hl.trans (Nat.mul_le_mul_left _ ((sum_le_card_nsmul _ _ _ hmax).trans
    (Nat.mul_le_mul_right _ (card_le_card sdiff_subset))))
  apply Nat.le_of_mul_le_mul_right _ ((Nat.zero_le _).trans_lt hp)
  exact hu.trans (by simp [mul_assoc,mul_comm,mul_left_comm])

end Turaudit.Cubic
