module

public import Audit.SmallLightSide

/-! The complete finite inequality for pairing at z. Two different projection bounds are allowed on the two state spaces. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Small
open Finset SimpleGraph Pairing Filter PowScale Real Topology
open scoped Classical
variable {W E : Type*} {S T : Finset E} {p : E → Twin W} {q Q n m : ℕ}
    {A : Option Bool → W} {v : W} {b : Bool} {s : W × W} {ρ : ℝ}
variable {L : Finset (Single W)} {U : Finset (Twin W)} {D B R H K F g : ℕ} {k : Bool}
variable {X Y V : Bool → ℕ}

theorem light [Fintype W] (sh : Shape L D) (hf : Few L Low.Step.z F)
    (hx : ∀ b, (locations L (row b)).card ≤ X b)
    (ha : ∀ b, Few L (joint b) (V b))
    (hy : ∀ b, (locations L (joint b)).card ≤ Y b)
    (h : Shut L m) (hc : Cap W m g) :
    let q := fun b => debitAt (X b) (V b) (Y b) F D
    L.card^2 ≤ (locations L Low.Step.z).card*((g+3)*(q false+q true+L.card*D^2)) := by
  intro q
  have hs (b : Bool) : Side L b (q b) := light_side sh hf (hx b) (ha b) (hy b)
  have hq (b : Bool) : q b ≤ q false+q true+L.card*D^2 := by cases b <;> omega
  have ht : L.card^2 ≤ (locations L Low.Step.z).card*(shared L).card :=
    FinCount.sharing (fun _ he => appears _ he)
  apply ht.trans
  apply Nat.mul_le_mul_left
  apply hc.total (p:=id) h (fun _ he => he)
  refine ⟨⟨fun b => (hs b).centre.relax (hq b),
    fun b k => ((hs b).wit k).relax (hq b),
    fun b k => ((hs b).next k).relax (hq b)⟩,?_,
    (repeat_wit sh).trans (Nat.le_add_left _ _)⟩
  intro b
  have hh := (hs (!b)).repeatRow.trans (hq (!b))
  rw [Bool.not_not] at hh
  exact hh

end Turaudit.Small
