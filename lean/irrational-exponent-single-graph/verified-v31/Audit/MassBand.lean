module

public import Audit.ZeroDiscard

/-! Extract a full dyadic band from any nonzero excess. At a threshold inside a band the whole band may be used, since the only local requirement is codegree at least two. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Subcritical
open Finset SimpleGraph Rect Cubic CycleGroup Filter PowScale
open scoped Classical
variable {W : Type*} [Fintype W] {H : Reln W} {G : SimpleGraph W}
    {x y w A : W} {a j K n R q L p : ℕ} {hn : R0.Legal n}

theorem choose_band (H : Reln W) (a : ℕ) :
    ∃ j, excess H a ≤ bins (Fintype.card W)*weight H j ∧
      (0<excess H a → a<wall j ∧ (0<a → 0<j) ∧ (band H j).Nonempty) := by
  let c := fun p => (code H p).card
  let S := univ.filter fun p => a<c p
  let V := range (bins (Fintype.card W))
  have hn : V.Nonempty := ⟨0,mem_range.mpr (Nat.succ_pos _)⟩
  obtain ⟨j,_,hj⟩ := exists_max_image V (fun i => ∑ p ∈ bucket S c i, c p) hn
  have hi : bucket S c j ⊆ band H j := by
    intro p hp
    exact mem_band.mpr (mem_filter.mp hp).2
  have he : excess H a ≤ bins (Fintype.card W)*(∑ p ∈ bucket S c j, c p) := by
    change ∑ p ∈ S, c p ≤ _
    rw [← by_bins S c c (B:=Fintype.card W) (fun _ _ => card_le_univ _) (fun _ _ h => h)]
    have hh := sum_le_card_nsmul _ _ _ hj
    simpa only [V,card_range,smul_eq_mul] using hh
  refine ⟨j,he.trans (Nat.mul_le_mul_left _ (sum_le_sum_of_subset hi)),?_⟩
  intro hp
  have ht : (bucket S c j).Nonempty := by
    by_contra hn'
    rw [not_nonempty_iff_eq_empty.mp hn',sum_empty,mul_zero] at he
    omega
  obtain ⟨p,hp'⟩ := ht
  have hv : a<(code H p).card := (mem_filter.mp (mem_filter.mp hp').1).2
  refine ⟨hv.trans_le (band_range (hi hp')).1,?_,p,hi hp'⟩
  intro ha
  rw [← (mem_band.mp (hi hp')).2]
  exact Nat.log_pos (by decide) (by omega)

theorem band_of_mass (H : Reln W) (h : 0<weight H j) : (band H j).Nonempty := by
  by_contra hn
  simp [weight,not_nonempty_iff_eq_empty.mp hn] at h

end Turaudit.Subcritical
