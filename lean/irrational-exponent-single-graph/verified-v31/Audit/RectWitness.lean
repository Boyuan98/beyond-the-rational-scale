module

public import Audit.RectPaths
public import Audit.ChooseThree

/-! Account for discarded paths at low-multiplicity witnesses. The two sorts have different degree caps. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Rect
open Finset SimpleGraph
open scoped Classical
variable {W : Type*} [Fintype W] (J : Reln W) (A b H : ℕ)
def links (i : W) := Pairing.choices univ (thin (rev J) A i)
def eligible := (rows (rev J)).filter fun i =>
  8*b*H < (links J A i).card ∧ 2*order (rev J) ≤ (links J A i).card
def many := ∑ i ∈ eligible J A b H, (links J A i).card

theorem in_links {i a x : W} : (a,x) ∈ links J A i ↔
    (code (rev J) (i,a)).card ≤ A ∧ i≠a ∧ J x i ∧ J x a := by
  rw [links,Pairing.mem_choices,and_iff_right (mem_univ _),in_thin]
  rfl

theorem absent {i : W} (hi : i ∉ rows (rev J)) : links J A i = ∅ := by
  apply eq_empty_of_forall_notMem
  rintro ⟨a,x⟩ ha
  exact hi (col _ ((in_links _ _).mp ha).2.2.1)

theorem all_links : paths (rev J) = (∑ i ∈ rows (rev J), (links J A i).card) + excess (rev J) A := by
  have he : (∑ i ∈ rows (rev J), (links J A i).card) = ∑ i, (links J A i).card :=
    sum_subset (subset_univ _) (fun i _ h => by rw [absent J A h,card_empty])
  rw [he,paths,← sum_filter_add_sum_filter_not univ (fun p => A < (code (rev J) p).card),
    add_comm,excess]
  congr 1
  rw [sum_filter,Fintype.sum_prod_type]
  simp only [links,Pairing.card_choices,thin,not_lt]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  split <;> simp

theorem account : paths (rev J) ≤ many J A b H +
    order (rev J)*(8*b*H+2*order (rev J)) + excess (rev J) A := by
  rw [all_links,← sum_filter_add_sum_filter_not (rows (rev J)) (fun i =>
    8*b*H < (links J A i).card ∧ 2*order (rev J) ≤ (links J A i).card)]
  apply Nat.add_le_add_right
  apply Nat.add_le_add_left
  apply le_trans _ (Nat.mul_le_mul_right _ (card_filter_le (rows (rev J)) (fun i => ¬ (8*b*H < (links J A i).card ∧
    2*order (rev J) ≤ (links J A i).card))))
  apply sum_le_card_nsmul
  intro i hi
  have hh := (mem_filter.mp hi).2
  omega

theorem witness_cube : many J A b H ^ 3 ≤
    order (rev J)^2 * ∑ i ∈ eligible J A b H, (links J A i).card^3 := by
  apply (pow_sum_le_card_mul_sum_pow (s:=eligible J A b H) (f:=fun i => (links J A i).card)
    (fun _ _ => Nat.zero_le _) 2).trans
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (card_filter_le _ _) _)

variable {J A H} {D : ℕ} (hH : ∀ i, deg (rev J) i ≤ H) (hD : ∀ x, deg J x ≤ D)
include hH hD

theorem links_bound (i : W) : (links J A i).card ≤ H*D := by
  apply le_trans _ (Nat.mul_le_mul_right _ (hH i))
  apply FinCount.upper (f:=Prod.snd)
  · rintro ⟨a,x⟩ hx
    exact (in_nb _).mpr ((in_links _ _).mp hx).2.2.1
  intro x _
  apply le_trans _ (hD x)
  apply card_le_card_of_injOn Prod.fst
  · rintro ⟨a,y⟩ ha
    obtain ⟨hh,hy⟩ := FinCount.mem.mp ha
    rw [← hy]
    exact (in_nb _).mpr ((in_links _ _).mp hh).2.2.2
  · exact fun _ hu _ hv he => Prod.ext he ((FinCount.mem.mp hu).2.trans (FinCount.mem.mp hv).2.symm)

end Turaudit.Rect
