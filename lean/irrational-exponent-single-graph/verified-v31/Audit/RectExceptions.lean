module

public import Audit.RectPaths

/-! Separate the exact diagonal cost from the tail of the local codegree distribution. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Rect
open Finset SimpleGraph
open scoped Classical
variable {W : Type*} [Fintype W] (J : Reln W) (B : ℕ)
def diagonal := (Pairing.choices univ (nb J)).image fun e => ((e.1,e.1),e.2)
def high := Pairing.choices (univ.filter fun p => B < (code J p).card) (code J)
def irregular := diagonal J ∪ high J B

theorem irregular_card : (irregular J B).card ≤ edges J + excess J B := by
  apply (card_union_le _ _).trans
  refine Nat.add_le_add (card_image_le.trans ?_) ?_
  · rw [Pairing.card_choices]
    exact le_rfl
  · rw [high,Pairing.card_choices]
    exact le_rfl

theorem irregular_mem {i x y : W} (hx : J x i) (hy : J y i) (he : i ∉ thin J B x y) :
    ((x,y),i) ∈ irregular J B := by
  by_cases h : x=y
  · subst y
    exact mem_union_left _ (mem_image.mpr ⟨(x,i),Pairing.mem_choices.mpr
      ⟨mem_univ _,(in_nb _).mpr hx⟩,rfl⟩)
  · have hh : B < (code J (x,y)).card := lt_of_not_ge (fun hl =>
      he ((in_thin _).mpr ⟨hl,h,hx,hy⟩))
    exact mem_union_right _ (Pairing.mem_choices.mpr ⟨mem_filter.mpr
      ⟨mem_univ _,hh⟩,(in_code _).mpr ⟨h,hx,hy⟩⟩)

end Turaudit.Rect
