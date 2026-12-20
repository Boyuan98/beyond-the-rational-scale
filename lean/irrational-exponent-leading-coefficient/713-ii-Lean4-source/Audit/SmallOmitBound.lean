module

public import Audit.SmallOmit

/-! For each witness one may charge pairs in two positions independently. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Small
open Finset SimpleGraph Pairing Filter PowScale Real Topology
open scoped Classical
variable {W E : Type*} {S T : Finset E} {p : E → Twin W} {q Q n m : ℕ}
    {A : Option Bool → W} {v : W} {b : Bool} {s : W × W} {ρ : ℝ}
variable {L : Finset (Single W)} {U : Finset (Twin W)} {D B R H K F g : ℕ} {k : Bool}
def witnesses (L : Finset (Single W)) := locations L Low.Step.w

theorem Shape.charge (h : Shape L D) (a : Slot) :
    (locations L (omitAt a)).card ≤ (witnesses L).card*D^2 := by
  obtain ⟨P,hp,hc,hi⟩ := representatives L (omitAt a)
  rw [← hc]
  apply FinCount.upper (f:=Low.Step.w) (fun _ he => appears Low.Step.w (hp he))
  intro w _
  have aux (x y : Slot) (hx : ∀ t u : Single W, axis x t=axis x u → axis y t=axis y u →
      omitAt a t=omitAt a u) : (FinCount.slice P Low.Step.w w).card ≤ D^2 := by
    obtain ⟨A,ha,hh⟩ := h.choices w x
    obtain ⟨B,hb,ht⟩ := h.choices w y
    apply le_trans _ (show (A ×ˢ B).card ≤ D^2 by rw [card_product,sq];exact Nat.mul_le_mul ha hb)
    apply card_le_card_of_injOn (fun t => (axis x t,axis y t))
    · intro t he
      obtain ⟨he,hw⟩ := FinCount.mem.mp he
      exact mem_product.mpr ⟨hh _ (hp he) hw,ht _ (hp he) hw⟩
    · intro t he u hf hu
      obtain ⟨h₁,h₂⟩ := Prod.mk.inj hu
      exact hi (FinCount.mem.mp he).1 (FinCount.mem.mp hf).1 (hx t u h₁ h₂)
  rcases a with _|b
  · exact aux (some false) (some true) (fun _ _ h₁ h₂ => by apply Prod.ext <;> assumption)
  · exact aux none (some (!b)) (fun _ _ h₁ h₂ => by apply Prod.ext <;> assumption)

end Turaudit.Small
