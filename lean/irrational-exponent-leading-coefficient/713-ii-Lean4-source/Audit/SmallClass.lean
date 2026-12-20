module

public import Audit.SmallTags

/-! Select all six frequency levels at once; later selections may only decrease the sizes of individual fibres. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Small
open Finset SimpleGraph Pairing Filter PowScale Real Topology
open scoped Classical
variable {W E : Type*} {S T : Finset E} {p : E → Twin W} {q Q n m : ℕ}
    {A : Option Bool → W} {v : W} {b : Bool} {s : W × W} {ρ : ℝ}
variable {L : Finset (Single W)} {U : Finset (Twin W)} {D B R H K F g : ℕ} {k : Bool}
variable {P : Finset (Single W)}

theorem Closed.sub (h : Closed L m) (hs : P ⊆ L) : Closed P m :=
  fun τ hτ => (h τ hτ).sub (image_mono _ hs)

abbrev Class (W : Type*) := Finset (Single W) × (Slot → ℕ) × (Slot → ℕ)

structure Levels (L : Finset (Single W)) (c : Class W) : Prop where
  inside : c.1 ⊆ L
  count : L.card ≤ (Rect.bins L.card)^6*c.1.card
  one : ∀ a, Level L c.1 (axis a) (c.2.1 a)
  two : ∀ a, Level L c.1 (omitAt a) (c.2.2 a)

theorem classify (L : Finset (Single W)) : ∃ c, Levels L c := by
  let Y := Slot → Fin (Rect.bins L.card)
  let f : Single W → Y × Y := fun e =>
    (fun a => indexOf L (axis a) e, fun a => indexOf L (omitAt a) e)
  let : Nonempty (Fin (Rect.bins L.card)) := ⟨⟨0,Nat.succ_pos _⟩⟩
  have hcard : (univ : Finset (Y × Y)).card = (Rect.bins L.card)^6 := by
    unfold Y
    rw [card_univ,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,slot_card]
    ring
  obtain ⟨y,_,hc⟩ := FinCount.average (S:=L) (f:=f) (fun _ _ => mem_univ _) univ_nonempty
  rw [hcard] at hc
  have hs : FinCount.slice L f y ⊆ L := fun _ he => (FinCount.mem.mp he).1
  refine ⟨(FinCount.slice L f y,wall ∘ y.1,wall ∘ y.2),hs,hc,fun a => ?_,fun a => ?_⟩
  · exact level hs (fun _ he => congrArg (fun t : Y × Y => t.1 a) (FinCount.mem.mp he).2)
  · exact level hs (fun _ he => congrArg (fun t : Y × Y => t.2 a) (FinCount.mem.mp he).2)

end Turaudit.Small
