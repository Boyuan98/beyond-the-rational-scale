module

public import Audit.FourRainbow

/-! Four-step paths with distinct colours for all pairs in a common large right set. A direct count excludes bad middle and second left indices before taking the product. -/
@[expose] public section
set_option autoImplicit false
set_option exponentiation.threshold 50000
noncomputable section
namespace Turaudit.Boards
open SimpleGraph Finset Pairing Low FinCount
open scoped Classical
variable {W : Type*} {U : Latin W} {V X Y : Finset W} {x y z a b : W} {d D r t : ℕ}

theorem Latin.rainbow_many {I : Finset W} (hi : I ⊆ X) (hr : 2*(r+2) ≤ I.card)
    (hx : x ∈ U.kept I (t+4)) (hy : y ∈ U.kept I (t+4)) :
    r*t^2 ≤ (U.roads X x y).card := by
  let M := U.middle I (t+4) x y
  let S := M \ {x,y}
  have hM : r+2 ≤ M.card :=
    Nat.le_of_mul_le_mul_left (hr.trans (Latin.middle_count hx hy)) (by decide)
  have hh : r ≤ S.card := by
    have h₂ : ({x,y} : Finset W).card ≤ 2 := by simpa only [card_singleton] using card_insert_le x ({y} : Finset W)
    have hu := le_card_sdiff ({x,y} : Finset W) M
    change M.card - ({x,y} : Finset W).card ≤ S.card at hu
    omega
  let T := fun z => choices (U.common x z) (U.safe x y z)
  have hb : choices S T ⊆ U.roads X x y := by
    rintro ⟨z,a,b⟩ he
    obtain ⟨hz,hb⟩ := mem_choices.mp he
    obtain ⟨ha,hb⟩ := mem_choices.mp hb
    obtain ⟨hz,hx⟩ := mem_sdiff.mp hz
    have hx' : z≠x ∧ z≠y := by simpa using hx
    obtain ⟨h₁,h₂⟩ := Latin.common_mem.mp ha
    obtain ⟨h₄,h₃⟩ := Latin.common_mem.mp (mem_sdiff.mp hb).1
    exact Latin.road.mpr ⟨hi (Latin.middle_ok hz).1,h₁,h₂,h₃,h₄,hx'.1,hx'.2,hb⟩
  refine le_trans ?_ (card_le_card hb)
  refine choices_ge _ _ hh ?_
  intro z hz
  obtain ⟨_,ha,hb⟩ := Latin.middle_ok (mem_sdiff.mp hz).1
  rw [sq]
  refine choices_ge _ _ (by omega) ?_
  intro a _
  have hf := U.safe_count x y z a
  omega

theorem Latin.supply (hu : U.left.card ≤ D) (h : ∀ x ∈ X, d ≤ (U.support x).card)
    (hp : 0<X.card*d) (hr : 4*D*(2*(r+2)) ≤ X.card*d) (ht : 64*D*(t+4) ≤ d^2) :
    ∃ Y ⊆ X, r ≤ Y.card ∧ ∀ x ∈ Y, ∀ y ∈ Y, r*t^2 ≤ (U.roads X x y).card := by
  obtain ⟨I,hi,hs,he⟩ := Latin.sample hu h hp hr ht
  have hh := Nat.le_of_mul_le_mul_left (hs.trans (Latin.keep_half he)) (by decide)
  exact ⟨U.kept I (t+4),(filter_subset _ _).trans hi,by omega,
    fun _ hx _ hy => Latin.rainbow_many hi hs hx hy⟩

end Turaudit.Boards
