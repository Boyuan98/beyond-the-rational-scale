module

public import Audit.RouteTags

/-! Two palettes with the same name type. Bounds for missing ordered pairs include the whole diagonal, regardless of how names were assigned off the covered portion. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Routing
open Selector Finset Transport Matching Boards Real Filter
open scoped Classical
variable {V : Type*} {A Z S : Finset V} {E F Y : Finset (V × V)} {N θ : ℝ}
    {C : Comp V} {i : Bool} {D : Finset (Finset (V × V))} {U : Bool → V → V} {T : V → V}
    {x y z : V}
variable {L : Type*}
variable [Fintype V] {P : Labels.Partial V L}

def holes (P : Labels.Partial V L) :=
  (univ : Finset (V × V)).filter fun p => ¬P.good p.1 p.2

theorem no_tag {p : V × V} : p ∈ holes P ↔ ¬P.good p.1 p.2 := by
  simp only [holes,mem_filter,mem_univ,true_and]

theorem holes_le (h : ∀ x y, P.good x y ↔ (x,y)∈covered D) :
    (holes P).card ≤ ((univ : Finset V).offDiag \ covered D).card + Fintype.card V := by
  let A := (univ : Finset V).image (fun x => (x,x))
  have hs : holes P ⊆ ((univ : Finset V).offDiag \ covered D) ∪ A := by
    rintro ⟨x,y⟩ hp
    by_cases he : x=y
    · subst y
      exact mem_union_right _ (on_image.mpr ⟨x,mem_univ _,rfl⟩)
    exact mem_union_left _ (mem_sdiff.mpr ⟨mem_offDiag.mpr
      ⟨mem_univ _,mem_univ _,he⟩,fun hh => no_tag.mp hp ((h x y).mpr hh)⟩)
  exact (card_le_card hs).trans ((card_union_le _ _).trans
    (Nat.add_le_add_left (card_image_le.trans_eq (card_univ : (univ : Finset V).card = _)) _))

abbrev Palette (N : ℝ) := Fin (⌈coverSize N fullCut⌉₊+1)

theorem Large.palette (h : Large N) :
    (Fintype.card (Palette N):ℝ) ≤ 3*coverSize N fullCut := by
  have he : 1≤coverSize N fullCut := one_le_rpow h.one.le (by norm_num [fullCut,epsilon])
  rw [Fintype.card_fin,Nat.cast_add,Nat.cast_one]
  linarith only [he,Matching.ceil_le he]

theorem Large.partial_tags (h : Large N) (hv : (Fintype.card V:ℝ) ≤ high N)
    (hc : Complete C N) (i : Bool) :
    ∃ P : Labels.Partial V (Palette N), Tagged C i P ∧
      ((holes P).card:ℝ) ≤ 2*needSize N fullCut := by
  have ho : off (univ : Finset V).offDiag := fun _ hp => (mem_offDiag.mp hp).2.2
  obtain ⟨D,hd,hs,hm⟩ := hc.decompose fullCut (by norm_num [fullCut,epsilon])
    (by norm_num [fullCut,epsilon]) i _ ho
  have he : D.card ≤ Fintype.card (Palette N) := by
    rw [Fintype.card_fin]
    exact Nat.le_succ_of_le (Nat.cast_le.mp (hs.trans (Nat.le_ceil _)))
  obtain ⟨P,hp,hj⟩ := tags hd ho he
  have hb : high N ≤ needSize N fullCut :=
    rpow_le_rpow_of_exponent_le h.one.le (by norm_num [fullCut,epsilon])
  have hi := Nat.cast_le (α:=ℝ) |>.mpr (holes_le hj)
  rw [Nat.cast_add] at hi
  exact ⟨P,hp,by linarith only [hi,hm,hv,hb]⟩

end Turaudit.Routing
