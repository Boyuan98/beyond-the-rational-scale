module

public import Audit.RectBuild

/-! Restrict to the rows through one pivot point and to its partners in an ordered codegree class. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Rect
open Finset SimpleGraph
open scoped Classical
variable {W : Type*} [Fintype W] (J : Reln W) (S : Finset (W × W)) (i : W)

def through : Reln W := fun x j => (i,j) ∈ S ∧ x ∈ code (rev J) (i,j)

theorem through_sub : Sub (through J S i) J :=
  fun _ _ h => ((in_code _).mp h.2).2.2

theorem through_size : order (through J S i) ≤ deg (rev J) i := by
  apply card_le_card
  intro x hx
  obtain ⟨j,hj⟩ := card_pos.mp ((in_rows _).mp hx)
  exact (in_nb _).mpr ((in_code _).mp ((in_nb _).mp hj).2).2.1

theorem through_deg (j : W) : deg (rev (through J S i)) j =
    if (i,j) ∈ S then (code (rev J) (i,j)).card else 0 := by
  by_cases h : (i,j) ∈ S
  · rw [ite_eq_left h,deg]
    congr 1
    ext x
    rw [in_nb]
    exact and_iff_right h
  · rw [ite_eq_right h,deg,card_eq_zero]
    exact eq_empty_of_forall_notMem fun _ hx => h ((in_nb _).mp hx).1

theorem through_band {D : ℕ} (hd : 0 < D)
    (ht : ∀ p ∈ S, (code (rev J) p).card ≤ D ∧ D ≤ 2*(code (rev J) p).card) :
    Band (rev (through J S i)) D := by
  refine ⟨hd,?_,?_⟩
  · intro j
    rw [through_deg]
    split
    · exact (ht _ ‹_›).1
    · exact Nat.zero_le _
  · intro j hj
    rw [in_rows,through_deg] at hj
    rw [through_deg]
    split
    · exact (ht _ ‹_›).2
    · simp_all

def mass := ∑ p ∈ S,(code (rev J) p).card

theorem split_mass : mass J S = ∑ i ∈ rows (rev J), edges (through J S i) := by
  have he : S = univ.filter fun p => p ∈ S := by ext; simp
  have hh : (∑ i ∈ rows (rev J), edges (through J S i)) = ∑ i, edges (through J S i) := by
    apply sum_subset (subset_univ _)
    intro y _ hy
    have hv := through_size J S y
    rw [deg_zero _ hy] at hv
    rw [edges_rows,card_eq_zero.mp (Nat.eq_zero_of_le_zero hv),sum_empty]
  rw [hh,mass,he,sum_filter,Fintype.sum_prod_type,← he]
  apply sum_congr rfl
  intro j _
  rw [← edges_rev (through J S j),edges]
  simp_rw [through_deg]

theorem peak (hp : 0 < mass J S) :
    ∃ i, mass J S ≤ order (rev J) * edges (through J S i) := by
  rw [split_mass] at hp ⊢
  have hs : (rows (rev J)).Nonempty := by
    by_contra hh
    simp [not_nonempty_iff_eq_empty.mp hh] at hp
  obtain ⟨j,_,hj⟩ := exists_max_image (rows (rev J)) (fun i => edges (through J S i)) hs
  exact ⟨j,sum_le_card_nsmul _ _ _ hj⟩

theorem class_le {H : ℕ} (ht : ∀ p ∈ S, (code (rev J) p).card ≤ H) :
    (∑ p ∈ S, (code (rev J) p).offDiag.card) ≤ H*mass J S := by
  rw [mass,mul_sum]
  apply sum_le_sum
  intro p hp
  have h := Count.offdiag_identity (code (rev J) p)
  rw [sq] at h
  exact le_trans (by omega : (code (rev J) p).offDiag.card ≤
    (code (rev J) p).card*(code (rev J) p).card) (Nat.mul_le_mul_right _ (ht p hp))

end Turaudit.Rect
