module

public import Audit.FourSample

/-! Delete rows with too many bad partners. For every surviving ordered pair, including equal endpoints, at least half the original vertices are common good partners. -/
@[expose] public section
set_option autoImplicit false
set_option exponentiation.threshold 50000
noncomputable section
namespace Turaudit.Boards
open SimpleGraph Finset Pairing Low FinCount
open scoped Classical
variable {W : Type*} {U : Latin W} {V X Y : Finset W} {x y z a b : W} {d D r t : ℕ}

def Latin.bad (U : Latin W) (X : Finset W) (t : ℕ) (x : W) :=
  X.filter fun z => (U.common x z).card < t

def Latin.kept (U : Latin W) (X : Finset W) (t : ℕ) :=
  X.filter fun x => 4*(U.bad X t x).card ≤ X.card

theorem Latin.tot_bad (U : Latin W) (X : Finset W) (t : ℕ) :
    ∑ x ∈ X, (U.bad X t x).card = (U.poor X t).card := by
  rw [← card_choices]
  have he : choices X (U.bad X t) = U.poor X t := by
    ext ⟨x,y⟩
    rw [mem_choices,Latin.poor_mem,Latin.bad,mem_filter]
  rw [he]

theorem Latin.keep_half (h : 32*(U.poor X t).card ≤ X.card^2) :
    X.card ≤ 2*(U.kept X t).card := by
  by_cases hp : X.card=0
  · omega
  let p := fun x => 4*(U.bad X t x).card ≤ X.card
  let R := X.filter fun x => ¬p x
  have hu : R.card*X.card ≤ 4*(U.poor X t).card := by
    rw [← U.tot_bad,mul_sum]
    calc
      _ = ∑ _ ∈ R, X.card := by simp
      _ ≤ ∑ x ∈ R, 4*(U.bad X t x).card := by
        apply sum_le_sum
        intro x hx
        exact (lt_of_not_ge (mem_filter.mp hx).2).le
      _ ≤ _ := sum_le_sum_of_subset (filter_subset _ _)
  have hv : 2*R.card ≤ X.card := by
    apply Nat.le_of_mul_le_mul_right _ (Nat.pos_of_ne_zero hp)
    rw [mul_assoc,← sq]
    omega
  have he : (U.kept X t).card + R.card = X.card := card_filter_add_card_filter_not p
  omega

def Latin.middle (U : Latin W) (X : Finset W) (t : ℕ) (x y : W) :=
  X \ (U.bad X t x ∪ U.bad X t y)

theorem Latin.middle_count (hx : x ∈ U.kept X t) (hy : y ∈ U.kept X t) :
    X.card ≤ 2*(U.middle X t x y).card := by
  have ha := (mem_filter.mp hx).2
  have hb := (mem_filter.mp hy).2
  have hc := card_union_le (U.bad X t x) (U.bad X t y)
  have hd := le_card_sdiff (U.bad X t x ∪ U.bad X t y) X
  unfold Latin.middle
  omega

theorem Latin.middle_ok (hz : z ∈ U.middle X t x y) :
    z ∈ X ∧ t ≤ (U.common x z).card ∧ t ≤ (U.common y z).card := by
  obtain ⟨hz,he⟩ := mem_sdiff.mp hz
  exact ⟨hz,le_of_not_gt fun h => he (mem_union_left _ (mem_filter.mpr ⟨hz,h⟩)),
    le_of_not_gt fun h => he (mem_union_right _ (mem_filter.mpr ⟨hz,h⟩))⟩

end Turaudit.Boards
