module

public import Audit.PolyPool
public import Audit.SelectField

/-! The field names on the extension and the desired images of the original elements are both local field maps. A checked equality forces membership in the corresponding candidate list. -/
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

def equal (ψ : ∀ ω, R → K ω) (χ : ∀ ω, E → K ω) (x : R) (a : E) (ω : Ω) :=
  χ ω a=ψ ω x

theorem reflect (g : Fields Γ χ) (a b : E) :
    Witness Γ 1 (fun ω => χ ω a=χ ω b → a=b) := by
  by_cases h : a=b
  · exact Witness.free fun _ _ => h
  exact (g.ne h).map (fun _ hw e => (hw e).elim)

omit [Field R] in
theorem member (g : Fields Γ χ) (hl : Select.Lists Γ S (equal ψ χ))
    (hc : ∀ x, (S x).card≤d) (x : R) (z : E) :
    Witness Γ (1+d) (fun ω => χ ω z=ψ ω x → z∈S x) := by
  have h := join_witnesses (S x) (fun a ω => χ ω z=χ ω a → z=a)
    (fun a _ => reflect g z a)
  have ht := (old (hl x) (by decide : 0<1)).both h
  rw [Nat.mul_one] at ht
  apply (ht.weaken (Nat.add_le_add_left (hc x) 1)).map
  rintro ω ⟨⟨a,ha⟩,hw⟩ he
  have hz := hw _ a.property (he.trans (show χ ω a=ψ ω x from ha).symm)
  exact hz.symm ▸ a.property

theorem linear (g : Fields Γ ψ) (i : ℕ) (x y : R) :
    Witness Γ (1+2*i+1+1) (fun ω => ψ ω (x+i*y)=ψ ω x+(i:K ω)*ψ ω y) := by
  apply (((g.nat i).both (g.mul i y)).both (g.add x (i*y))).map
  intro ω h
  rw [h.2,h.1.2,h.1.1]

end Turaudit.LiftSelect
