module

public import Audit.BaseLegal

/-! The steps produced at distinct witnesses are disjoint even before any colouring. Only witnesses with a large enough menu are charged. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Subcritical
open Finset SimpleGraph Rect Cubic CycleGroup Turaudit.Small Filter PowScale
open scoped Classical
variable {W : Type*} [Fintype W] {H : Reln W} {G : SimpleGraph W}
    {x y w A : W} {a j K n R q L p : ℕ} {hn : R0.Legal n}
variable {t u : Record W} {S : Finset (Record W)} {all : Bool} {τ : Slot → Slot}
variable {P Y : Type*} [Fintype P] [Fintype Y] {I : P → Y → Prop}

def entry (hn : R0.Legal n) (G : SimpleGraph W) (H : Reln W) (K j : ℕ) (all : Bool) (w : W) :=
  (samples hn G K (Pick.x (menu H j w)) (Pick.y (menu H j w)) all).image (pack3 w)

def batch (hn : R0.Legal n) (G : SimpleGraph W) (H : Reln W) (K j : ℕ) (all : Bool) :=
  univ.biUnion (entry hn G H K j all)

theorem in_batch (h : Inside G H) (ht : t ∈ batch hn G H K j all) :
    ReadyStep hn G H K j all t := by
  obtain ⟨w,_,he⟩ := mem_biUnion.mp ht
  obtain ⟨p,hp,rfl⟩ := mem_image.mp he
  refine ⟨actions_pack _,fun τ hτ => ?_⟩
  rw [change_pack]
  exact play_pack h (at_sample.mp hp τ hτ)

def tall (H : Reln W) (j q : ℕ) := univ.filter fun w => q ≤ (menu H j w).card

theorem Data.groupCount (h : Data G H j R) (e : Glue.Edge I)
    (hf : (Glue.final (Glue.triple (Glue.small hn)) I).Free G)
    (hc : Check all R (Glue.avoidSize (Glue.small hn) I) (poolCap j R) q) :
    let K := 4*Glue.avoidSize (Glue.small hn) I
    (tall H j q).card*q^3 ≤ 32*(batch hn G H K j all).card := by
  intro K
  let T := batch hn G H K j all
  have hh : ∀ t ∈ T, Rect.pivot t ∈ (univ : Finset W) := fun _ _ => mem_univ _
  rw [← smul_eq_mul,← sum_const,FinCount.split hh,mul_sum]
  apply le_trans _ (sum_le_sum_of_subset (subset_univ (tall H j q)))
  apply sum_le_sum
  intro w hw
  apply (h.sample e hf hc (mem_filter.mp hw).2).trans
  apply Nat.mul_le_mul_left
  apply card_le_card_of_injOn (pack3 w) _ (pack_inj _ _).injOn
  exact fun p hp => FinCount.mem.mpr
    ⟨mem_biUnion.mpr ⟨w,mem_univ _,mem_image.mpr ⟨p,hp,rfl⟩⟩,rfl⟩

end Turaudit.Subcritical
