module

public import Audit.BaseMenuSizes

/-! Neighbour sampling at a witness: ordered menu entries are uniform, but the induced point distribution is not required to be uniform. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Subcritical
open Finset SimpleGraph Rect Cubic CycleGroup Pairing Filter PowScale
open scoped Classical
variable {W : Type*} [Fintype W] {H : Reln W} {G : SimpleGraph W}
    {x y w A : W} {a j K n R q L p : ℕ} {hn : R0.Legal n}

theorem Data.distribution (h : Data G H j R) (w : W) :
    Glue.Incidences G (Pick.x (menu H j w)) (Pick.y (menu H j w)) R := by
  let S := menu H j w
  refine ⟨?_,?_,?_,?_,?_⟩
  · rintro ⟨⟨A,x⟩,he⟩
    exact (h.inside.adj _ _ ((in_code H).mp (in_menu.mp he).2).2.2).symm
  · rintro ⟨⟨A,x⟩,_⟩ ⟨⟨B,y⟩,_⟩ he
    exact Subtype.ext (Prod.ext (Prod.mk.inj he).2 (Prod.mk.inj he).1)
  · intro x
    apply le_trans _ (h.right x)
    apply card_le_card_of_injOn (Pick.y S)
    · rintro ⟨⟨A,y⟩,he⟩ hh
      have hy : y=x := (mem_filter.mp hh).2
      subst y
      exact (in_nb _).mpr ((in_code H).mp (in_menu.mp he).2).2.2
    · exact fun _ he _ hf hx =>
        Subtype.ext (Prod.ext hx ((mem_filter.mp he).2.trans (mem_filter.mp hf).2.symm))
  · intro A
    apply le_trans _ (h.left w)
    apply card_le_card_of_injOn (Pick.x S)
    · rintro ⟨⟨B,y⟩,he⟩ _
      exact (in_nb H).mpr ((in_code H).mp (in_menu.mp he).2).2.1
    · exact fun _ he _ hf hx =>
        Subtype.ext (Prod.ext ((mem_filter.mp he).2.trans (mem_filter.mp hf).2.symm) hx)
  · rw [Fintype.card_coe]
    apply le_trans _ (two h.depth H w)
    apply Nat.mul_le_mul_left
    apply card_le_card
    intro A ha
    obtain ⟨⟨⟨B,y⟩,he⟩,_,rfl⟩ := mem_image.mp ha
    exact in_lines.mpr (in_menu.mp he).1

theorem bases (H : Reln W) (j : ℕ) (w : W) :
    univ.image (Pick.y (menu H j w)) ⊆ lines H j w := by
  intro A ha
  obtain ⟨⟨⟨B,y⟩,he⟩,_,rfl⟩ := mem_image.mp ha
  exact in_lines.mpr (in_menu.mp he).1

end Turaudit.Subcritical
