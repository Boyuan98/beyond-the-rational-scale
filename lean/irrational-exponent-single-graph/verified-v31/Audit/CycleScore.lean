module

public import Audit.CycleCounts

/-! Finite maximization of the exact score. A reversal interchanges the two pair classes and preserves the number of ordered four-cycles. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.CycleGroup
open Finset SimpleGraph Rect High Pairing
open scoped Classical
variable {W : Type*} [Fintype W] {H : Reln W} {J : SimpleGraph W}
    {x y i c : W} {p q : W × W} {a d j K : ℕ}

theorem band_index (h : p ∈ band H a) : a ∈ range (bins (Fintype.card W)) := by
  rw [← (mem_band.mp h).2]
  exact mem_range.mpr (Nat.lt_succ_of_le (Nat.log_mono_right (card_le_univ _)))

def score (H : Reln W) (t : ℕ × ℕ) : ℚ :=
  ((group H t.1 t.2).card:ℚ)^12/(wall (min t.1 t.2):ℚ)^5

theorem maximum (H : Reln W) :
    ∃ a d : ℕ, ∀ i j, (group H i j).card^12*wall (min a d)^5 ≤
        (group H a d).card^12*wall (min i j)^5 := by
  let B := range (bins (Fintype.card W))
  have hb : B.Nonempty := ⟨0,mem_range.mpr (Nat.succ_pos _)⟩
  obtain ⟨⟨a,d⟩,_,hm⟩ := exists_max_image (B ×ˢ B) (score H) (hb.product hb)
  refine ⟨a,d,fun i j => ?_⟩
  rcases (group H i j).eq_empty_or_nonempty with hh|⟨⟨p,q⟩,he⟩
  · simp [hh]
  obtain ⟨hp,hq,_⟩ := mem_group.mp he
  have hw := hm (i,j) (mem_product.mpr ⟨band_index hp,band_index hq⟩)
  have hx := (div_le_div_iff₀
    (pow_pos (Nat.cast_pos.mpr (wall_pos (min i j)) : (0:ℚ)<_) 5)
    (pow_pos (Nat.cast_pos.mpr (wall_pos (min a d)) : (0:ℚ)<_) 5)).mp hw
  exact_mod_cast hx

def Dominates (H : Reln W) (M P : ℕ) :=
  ∀ i j, (group H i j).card^12*P^5 ≤ M^12*wall i^5

structure First (H I : Reln W) (a d : ℕ) : Prop where
  direction : I=H ∨ I=rev H
  ordered : d≤a
  original : Dominates H (group I a d).card (wall d)
  selected : Dominates I (group I a d).card (wall d)

theorem select (H : Reln W) : ∃ I a d, First H I a d := by
  obtain ⟨a,d,hm⟩ := maximum H
  rcases le_total d a with hd|hd
  · have hh : Dominates H (group H a d).card (wall d) := by
      intro i j
      have ht := hm i j
      rw [min_eq_right hd] at ht
      exact ht.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (wall_mono (min_le_left _ _)) _))
    exact ⟨H,a,d,Or.inl rfl,hd,hh,hh⟩
  · refine ⟨rev H,d,a,Or.inr rfl,hd,?_,?_⟩
    · intro i j
      have ht := hm i j
      rw [min_eq_left hd,dual_card H a d] at ht
      exact ht.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (wall_mono (min_le_left _ _)) _))
    · intro i j
      have ht := hm j i
      rw [min_eq_left hd,dual_card H a d,dual_card H j i] at ht
      exact ht.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (wall_mono (min_le_right _ _)) _))

end Turaudit.CycleGroup
