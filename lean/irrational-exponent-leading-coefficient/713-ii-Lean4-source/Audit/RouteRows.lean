module

public import Audit.RouteKeep

/-! Restrict both partial labels to the selected subtype. Count unavailable diagonal comparisons for inactive gates using the same set of missing partners. -/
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
variable {P : Bool → Labels.Partial V L}
variable {B : Finset V}

def restrict (B : Finset V) (Q : Labels.Partial V L) : Labels.Partial (↥B) L where
  good x y := Q.good x.val y.val
  tag x y := Q.tag x.val y.val
  off _ _ h := fun he => Q.off _ _ h (congrArg Subtype.val he)
  inj _ _ _ h₁ h₂ he := Subtype.ext (Q.inj _ _ _ h₁ h₂ he)

def pull (B : Finset V) (U : Bool → V → V) (i : Bool) (x : ↥B) := U i x.val

theorem bound_row {R : Finset (↥B)} (hb : B ⊆ kept S E) (x : ↥B)
    (h : ∀ y∈R, (x.val,y.val)∈E) : 100*R.card ≤ S.card := by
  have hs : B ⊆ S := hb.trans subset_kept
  have hc : R.card ≤ (row S E x.val).card := by
    apply card_le_card_of_injOn Subtype.val _ Subtype.val_injective.injOn
    exact fun y hy => on_filter.mpr ⟨hs y.property,h y hy⟩
  exact (Nat.mul_le_mul_left 100 hc).trans (on_filter.mp (hb x.property)).2

theorem few_marks (hb : B ⊆ kept S (misses S P U T)) (hh : S.card ≤ 2*B.card)
    (i : Bool) (x : ↥B) :
    4*(Labels.miss (restrict B (P i)) x).card ≤ Fintype.card (↥B) := by
  have hs : B ⊆ S := hb.trans subset_kept
  have he : 100*(Labels.miss (restrict B (P i)) x).card ≤ S.card :=
    bound_row hb x (fun y hy => misses_tag i (hs x.property) (hs y.property) (on_filter.mp hy).2)
  rw [Fintype.card_coe]
  omega

theorem few_bad (hb : B ⊆ kept S (misses S P U T)) (ht : Tagged C true (P true))
    (i : Bool) (x : ↥B) : 100*(Selector.bad C (pull B U) T i x).card ≤ S.card := by
  have hs : B ⊆ S := hb.trans subset_kept
  apply bound_row hb x
  intro y hy
  exact misses_switch i (hs x.property) (hs y.property) (fun h =>
    (on_filter.mp hy).2 (ht _ _ _ _ h h rfl))

end Turaudit.Routing
