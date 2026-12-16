module

public import Audit.TableLatin

/-! A double count for four-step walks. Both estimates include the diagonal of the right part. -/
@[expose] public section
set_option autoImplicit false
set_option exponentiation.threshold 50000
noncomputable section
namespace Turaudit.Boards
open SimpleGraph Finset Pairing Low FinCount
open scoped Classical
variable {W : Type*} {U : Latin W} {V X Y : Finset W} {x y z a b : W} {d D r t : ℕ}

def Latin.neigh (U : Latin W) (X : Finset W) (a : W) := X.filter fun x => U.edge x a
def Latin.common (U : Latin W) (x y : W) := U.left.filter fun a => U.edge x a ∧ U.edge y a
def Latin.poor (U : Latin W) (X : Finset W) (t : ℕ) :=
  (X ×ˢ X).filter fun z => (U.common z.1 z.2).card < t

theorem Latin.neigh_mem : x ∈ U.neigh X a ↔ x ∈ X ∧ U.edge x a := mem_filter
theorem Latin.common_mem : a ∈ U.common x y ↔ U.edge x a ∧ U.edge y a :=
  ⟨fun h => (mem_filter.mp h).2,fun h => mem_filter.mpr ⟨U.hit h.1,h⟩⟩
theorem Latin.poor_mem :
    (x,y) ∈ U.poor X t ↔ x ∈ X ∧ y ∈ X ∧ (U.common x y).card<t := by
  rw [Latin.poor,mem_filter,mem_product,and_assoc]

theorem Latin.incidence_sum (U : Latin W) (X : Finset W) :
    ∑ a ∈ U.left, (U.neigh X a).card = ∑ x ∈ X, (U.support x).card := by
  simp only [Latin.neigh,Latin.support,card_filter]
  rw [sum_comm]

theorem Latin.square (h : ∀ x ∈ X, d ≤ (U.support x).card) :
    (X.card*d)^2 ≤ U.left.card * ∑ a ∈ U.left, (U.neigh X a).card^2 := by
  have hs : X.card*d ≤ ∑ a ∈ U.left, (U.neigh X a).card := by
    rw [U.incidence_sum]
    simpa using sum_le_sum (s:=X) (f:=fun _ => d) h
  exact (Nat.pow_le_pow_left hs 2).trans sq_sum_le_card_mul_sum_sq

theorem Latin.bad_sum (U : Latin W) (X : Finset W) (t : ℕ) :
    ∑ a ∈ U.left, (U.poor (U.neigh X a) t).card ≤ X.card^2*t := by
  rw [← card_choices]
  let T : W × W → Finset W := fun p =>
    if (U.common p.1 p.2).card<t then U.common p.1 p.2 else ∅
  have ht : ∀ p, (T p).card ≤ t := by
    intro p
    unfold T
    split
    · omega
    · simp
  have hh := choices_le (S:=X ×ˢ X) (T:=T) (fun _ _ => ht _)
  rw [card_product,← sq] at hh
  apply le_trans _ hh
  apply card_le_card_of_injOn Prod.swap
  · rintro ⟨a,x,y⟩ h
    obtain ⟨_,hx⟩ := mem_choices.mp h
    obtain ⟨ha,hb,hc⟩ := Latin.poor_mem.mp hx
    obtain ⟨hx,ha⟩ := Latin.neigh_mem.mp ha
    obtain ⟨hy,hb⟩ := Latin.neigh_mem.mp hb
    change ((x,y),a) ∈ choices (X ×ˢ X) T
    rw [mem_choices]
    refine ⟨mem_product.mpr ⟨hx,hy⟩,?_⟩
    unfold T
    rw [ite_eq_left hc]
    exact Latin.common_mem.mpr ⟨ha,hb⟩
  · exact Prod.swap_injective.injOn

end Turaudit.Boards
