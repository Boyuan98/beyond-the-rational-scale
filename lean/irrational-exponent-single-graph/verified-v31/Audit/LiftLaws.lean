module

public import Audit.LiftList

/-! All four consistency checks for the finite selection lemma are now derived from elementary field facts and the root lists. The linear combination test includes membership of its output. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.LiftSelect
open Finset Local Polynomial
open scoped Classical
variable {Ω : Type*} {Γ : Set (Ω → Prop)} {u v b d : ℕ}
    {R : Type} [Field R] {K : Ω → Type} [∀ ω, Field (K ω)]
    {θ : ∀ ω, R → K ω} {σ : ∀ ω, K ω ≃+* K ω}
variable {E : Type} [Field E] {χ : ∀ ω, E → K ω} {ι : R →+* E}
variable {ψ : ∀ ω, R → K ω} {S : R → Finset E}

def cost (d : ℕ) := 10+4*d^4+d

theorem laws (g : Fields Γ ψ) (h : Fields Γ χ)
    (hc : ∀ x, (S x).card≤d) (hl : Select.Lists Γ S (equal ψ χ)) :
    Select.Laws Γ S (equal ψ χ) d (cost d) where
  small := hc
  lists := hl
  linear := by
    intro x y a _ z _ i hi
    have hm := member h hl hc (x+i*y) (a+i*z)
    apply (((linear g i x y).both (linear h i a z)).both hm).weaken
      (v:=cost d) (by unfold cost;omega) |>.map
    rintro ω ⟨⟨h₁,h₂⟩,hw⟩ ha hz
    unfold equal at *
    have he : χ ω (a+i*z)=ψ ω (x+i*y) := by rw [h₁,h₂,ha,hz]
    exact ⟨hw he,he⟩
  one := by
    intro a _
    apply ((g.one.both h.one).both (reflect h a 1)).weaken
      (v:=cost d) (by unfold cost;omega) |>.map
    rintro ω ⟨⟨h₁,h₂⟩,hw⟩ ha
    exact hw (ha.trans (h₁.trans h₂.symm))
  add := by
    intro x y a _ z _ c _
    apply (((g.add x y).both (h.add a z)).both (reflect h c (a+z))).weaken
      (v:=cost d) (by unfold cost;omega) |>.map
    rintro ω ⟨⟨h₁,h₂⟩,hw⟩ ha hz he
    unfold equal at *
    apply hw
    rw [he,h₁,h₂,ha,hz]
  mul := by
    intro x y a _ z _ c _
    apply (((g.mul x y).both (h.mul a z)).both (reflect h c (a*z))).weaken
      (v:=cost d) (by unfold cost;omega) |>.map
    rintro ω ⟨⟨h₁,h₂⟩,hw⟩ ha hz he
    unfold equal at *
    apply hw
    rw [he,h₁,h₂,ha,hz]

end Turaudit.LiftSelect
