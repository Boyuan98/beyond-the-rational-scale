module

public import Audit.SmallLightRate

/-! At the pivot each step gives two supported pairs determining the triple. Cauchy removes the need for minimum final frequencies after the six cuts. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Small
open Finset SimpleGraph Pairing Filter PowScale Real Topology
open scoped Classical
variable {W E : Type*} {S T : Finset E} {p : E → Twin W} {q Q n m : ℕ}
    {A : Option Bool → W} {v : W} {b : Bool} {s : W × W} {ρ : ℝ}
variable {L : Finset (Single W)} {U : Finset (Twin W)} {D B R H K F g : ℕ} {k : Bool}

def fibres (L : Finset (Single W)) (b : Bool) (w : W) :=
  FinCount.slice (locations L (joint b)) Prod.fst w

theorem part_sum (L : Finset (Single W)) (b : Bool) :
    ∑ w ∈ locations L Low.Step.z, (fibres L b w).card = (locations L (joint b)).card := by
  symm
  apply FinCount.split
  intro t ht
  obtain ⟨e,he,rfl⟩ := occurs.mp ht
  exact appears Low.Step.z he

theorem product_cap (sh : Shape L D) (w : W) :
    (FinCount.slice L Low.Step.z w).card ≤ (fibres L false w).card*(fibres L true w).card := by
  rw [← card_product]
  apply card_le_card_of_injOn (fun t => (joint false t,joint true t))
  · intro e he
    obtain ⟨he,hz⟩ := FinCount.mem.mp he
    exact mem_product.mpr ⟨FinCount.mem.mpr ⟨appears (joint false) he,hz⟩,
      FinCount.mem.mpr ⟨appears (joint true) he,hz⟩⟩
  · intro e he f hf hx
    obtain ⟨h₁,h₂⟩ := Prod.mk.inj hx
    exact sh.eq (b:=false) (FinCount.mem.mp he).1 (FinCount.mem.mp hf).1
      (congrArg Prod.fst h₁) (congrArg Prod.snd h₁) (congrArg Prod.snd h₂)

theorem spread (sh : Shape L D) (hf : Few L Low.Step.z F) :
    L.card^2 ≤ F*(locations L (joint false)).card*(locations L (joint true)).card := by
  rw [← part_sum,← part_sum,mul_sum _ _ F]
  have hh : ∀ t ∈ L, t.z ∈ locations L Low.Step.z := fun _ he => appears _ he
  rw [FinCount.split hh]
  apply sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun _ _ => Nat.zero_le _) (fun _ _ => Nat.zero_le _)
  intro x _
  rw [sq,mul_assoc]
  exact Nat.mul_le_mul (hf _) (product_cap sh x)

end Turaudit.Small
