module

public import Audit.FourTrim

/-! An integral four-edge walk bound, with independently specified integer targets for the retained right set and the inner codegree. -/
@[expose] public section
set_option autoImplicit false
set_option exponentiation.threshold 50000
noncomputable section
namespace Turaudit.Boards
open SimpleGraph Finset Pairing Low FinCount
open scoped Classical
variable {W : Type*} {U : Latin W} {V X Y : Finset W} {x y z a b : W} {d D r t : ℕ}

def Latin.ways (U : Latin W) (X : Finset W) (x y : W) := choices X fun z =>
  U.common x z ×ˢ U.common y z

theorem Latin.way :
    (z,a,b) ∈ U.ways X x y ↔ z∈X ∧ (U.edge x a ∧ U.edge z a) ∧ U.edge y b ∧ U.edge z b := by
  rw [Latin.ways,mem_choices,mem_product,Latin.common_mem,Latin.common_mem]

theorem Latin.many {I : Finset W} (hi : I ⊆ X) (hr : 2*r ≤ I.card)
    (hx : x ∈ U.kept I t) (hy : y ∈ U.kept I t) : r*t^2 ≤ (U.ways X x y).card := by
  have ha : r ≤ (U.middle I t x y).card :=
    Nat.le_of_mul_le_mul_left (hr.trans (Latin.middle_count hx hy)) (by decide)
  let T := fun z => U.common x z ×ˢ U.common y z
  have hb : choices (U.middle I t x y) T ⊆ U.ways X x y := by
    rintro ⟨z,a,b⟩ hz
    obtain ⟨hz,he⟩ := mem_choices.mp hz
    exact mem_choices.mpr ⟨hi (Latin.middle_ok hz).1,he⟩
  apply le_trans _ (card_le_card hb)
  refine choices_ge _ _ ha ?_
  intro z hz
  obtain ⟨_,ha,hb⟩ := Latin.middle_ok hz
  unfold T
  rw [card_product,sq]
  exact Nat.mul_le_mul ha hb

theorem Latin.four (hu : U.left.card ≤ D) (h : ∀ x ∈ X, d ≤ (U.support x).card)
    (hp : 0<X.card*d) (hr : 4*D*(2*r) ≤ X.card*d) (ht : 64*D*t ≤ d^2) :
    ∃ Y ⊆ X, r ≤ Y.card ∧ ∀ x ∈ Y, ∀ y ∈ Y, r*t^2 ≤ (U.ways X x y).card := by
  obtain ⟨I,hi,hs,he⟩ := Latin.sample hu h hp hr ht
  refine ⟨U.kept I t,(filter_subset _ _).trans hi,
    Nat.le_of_mul_le_mul_left (hs.trans (Latin.keep_half he)) (by decide),?_⟩
  exact fun _ hx _ hy => Latin.many hi hs hx hy

end Turaudit.Boards
