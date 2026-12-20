module

public import Audit.RouteDilation

/-! Count starts used by two distinct matchings. The diagonal in the second moment is charged separately, including all occurrences with the same matching. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Routing
open Selector Finset Transport Matching Boards Real Filter
open scoped Classical
variable {V : Type*} {A Z S : Finset V} {E F Y : Finset (V × V)} {N θ : ℝ}
    {C : Comp V} {i : Bool} {D : Finset (Finset (V × V))} {U : Bool → V → V} {T : V → V}
    {x y z : V}
open Pairing FinCount

def startsOf (D : Finset (Finset (V × V))) := choices D dom

theorem many_domain (h : Pack C i N θ E D) : (covered D).card ≤ (startsOf D).card := by
  apply card_biUnion_le.trans
  unfold startsOf
  rw [card_choices]
  apply sum_le_sum
  exact fun _ hy => (size_dom (h.matching _ hy)).symm.le

def meetAt (e : Finset (V × V) × Finset (V × V)) := dom e.1 ∩ dom e.2

theorem twin_bound (D : Finset (Finset (V × V))) :
    (twins (startsOf D) Prod.snd).card ≤
      (startsOf D).card + (choices D.offDiag meetAt).card := by
  let J := (startsOf D).image (fun a => (a,a))
  let K := (choices D.offDiag meetAt).image (fun e => ((e.1.1,e.2),(e.1.2,e.2)))
  have hs : twins (startsOf D) Prod.snd ⊆ J ∪ K := by
    rintro ⟨⟨Y,x⟩,F,y⟩ hp
    obtain ⟨⟨hx,hy⟩,he⟩ := twins_mem.mp hp
    change x=y at he
    subst y
    by_cases hs : Y=F
    · subst F
      exact mem_union_left _ (on_image.mpr ⟨_,hx,rfl⟩)
    obtain ⟨hY,hx⟩ := mem_choices.mp hx
    obtain ⟨hF,hy⟩ := mem_choices.mp hy
    exact mem_union_right _ (on_image.mpr ⟨((Y,F),x),mem_choices.mpr
      ⟨mem_offDiag.mpr ⟨hY,hF,hs⟩,mem_inter.mpr ⟨hx,hy⟩⟩,rfl⟩)
  exact (card_le_card hs).trans ((card_union_le _ _).trans
    (Nat.add_le_add card_image_le card_image_le))

end Turaudit.Routing
