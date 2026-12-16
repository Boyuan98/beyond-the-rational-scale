module

public import Audit.CycleBoard

/-! Translate between pairs, ordered paths and ordered cycles on a single band. The loss of the diagonal is paid for bands of codegree at least two. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.CycleGroup
open Finset SimpleGraph Rect High Pairing
open scoped Classical
variable {W : Type*} [Fintype W] {H : Reln W} {J : SimpleGraph W}
    {x y i c : W} {p q : W × W} {a d j K : ℕ}

theorem wall_le (h : Inside J H) (hk : ∀ x, J.degree x ≤ K) (ha : p ∈ band H a) :
    wall a ≤ 2*K :=
  (band_range ha).2.trans (Nat.mul_le_mul_left _
    ((code_le _ _).trans ((h.degree _).trans (hk _))))

theorem weight_le (H : Reln W) (a : ℕ) : weight H a ≤ paths H :=
  sum_le_sum_of_subset (subset_univ _)

theorem paths_cap (h : Inside J H) (hk : ∀ x, J.degree x ≤ K) :
    paths H ≤ Fintype.card W*K^2 := by
  have hh : paths H + edges (rev H) ≤ Fintype.card W*K^2 := by
    have hx := squares (rev H)
    rw [rev_rev] at hx
    rw [hx]
    simpa only [card_univ,smul_eq_mul] using
      sum_le_card_nsmul univ (fun x => deg (rev H) x^2) (K^2)
        (fun x _ => Nat.pow_le_pow_left ((h.dual.degree _).trans (hk x)) _)
  exact (Nat.le_add_right _ _).trans hh

theorem frames_cap (H : Reln W) (a : ℕ) : wall a*(band H a).card ≤ 2*weight H a := by
  rw [weight,mul_sum,mul_comm (wall a),← smul_eq_mul,← sum_const]
  exact sum_le_sum fun _ ha => (band_range ha).2

theorem upper_cycles (H : Reln W) (a : ℕ) :
    (slots H a).card ≤ wall a*weight H a := by
  rw [slots,card_choices,weight,mul_sum]
  apply sum_le_sum
  intro p hp
  have hx := Count.offdiag_identity (code H p)
  apply (Nat.le_add_right _ _).trans (hx.trans_le _)
  rw [sq]
  exact Nat.mul_le_mul_right _ (band_range hp).1

theorem lower_cycles (H : Reln W) (ha : 0<a) :
    wall a*weight H a ≤ 4*(slots H a).card := by
  rw [slots,card_choices,weight,mul_sum,mul_sum]
  apply sum_le_sum
  intro p hp
  have hd : 2 ≤ (code H p).card :=
    (Nat.log_pos_iff.mp (show 0 < idx H p from ha.trans_eq (mem_band.mp hp).2.symm)).1
  have hw := Nat.mul_le_mul_right (code H p).card (band_range hp).2
  nlinarith only [hw,hd,Count.offdiag_identity (code H p)]

theorem slot_pos (hs : (slots H a).Nonempty) : 0<a := by
  obtain ⟨⟨p,q⟩,ht⟩ := hs
  obtain ⟨hp,hq⟩ := mem_choices.mp ht
  obtain ⟨hi,hc,hic⟩ := mem_offDiag.mp hq
  rw [← (mem_band.mp hp).2]
  exact Nat.log_pos (by decide) (one_lt_card.mpr ⟨_,hi,_,hc,hic⟩)

theorem smaller (H : Reln W) (a d : ℕ) :
    (group H a d).card ≤ wall d * paths (rev H) := by
  rw [dual_card]
  exact (card_le_card (show group (rev H) d a ⊆ slots (rev H) d from filter_subset _ _)).trans
    ((upper_cycles _ _).trans (Nat.mul_le_mul_left _ (weight_le _ _)))

end Turaudit.CycleGroup
