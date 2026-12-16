module

public import Audit.InnerDisplay

/-! A two-line argument checks equality of actual intercepts before counting. It avoids having to pull all 106 forced zeroes back to the recovered field. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Inner
open Finset Local Readout
open scoped Classical
variable {k : ℕ} {R L J : Type} [Field R] [Field L] [Fintype J]
variable {P : Roster k R L J} {Ω : Type*} {Γ : Set (Ω → Prop)}
    {T : Ω → PlaneModel.Tower k} {ψ : ∀ ω, R → (T ω).K}
    {φ : ∀ ω, L → (T ω).a.L}
variable (g : Display P Γ T ψ φ) (hc : Cons Γ (budget k))
include g hc

theorem Display.inj : Function.Injective P.key := by
  intro i j he
  have h₁ : (P.pair i).1=(P.pair j).1 := congrArg (fun r => r.1) he
  have h₂ : (P.slots i).tail=(P.slots j).tail :=
    congrArg (fun r => r.2.1) he
  have h₃ : (P.slots i).arg=(P.slots j).arg :=
    congrArg (fun r => r.2.2.val) he
  apply P.inj
  refine Prod.ext h₁ (g.outer.reflect hc ?_ (by unfold budget;omega : 1+1+1≤budget k))
  apply ((g.lines i).both (g.lines j)).map
  rintro ω ⟨⟨hi,ei⟩,hj,ej⟩
  have he : P.named (ψ ω) i=P.named (ψ ω) j := by
    apply (T ω).identify hi hj (congrArg (ψ ω) h₁)
    · rw [ei,ej]
      exact congrArg (φ ω) h₃
    rw [ei,ej]
    exact congrArg (fun v => φ ω ∘ v) h₂
  exact congrArg Prod.snd he

variable [Fintype L] [Fintype R]

theorem Display.pairs :
    Fintype.card J≤Fintype.card R*(Fintype.card L)^(k-118)*P.S.card := by
  have h := Fintype.card_le_of_injective _ (g.inj hc)
  rw [Fintype.card_prod,Fintype.card_prod,Fintype.card_fun,
    Fintype.card_fin,Fintype.card_coe,←Nat.mul_assoc] at h
  exact h

end Turaudit.Inner
