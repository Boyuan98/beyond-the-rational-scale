module

public import Audit.EliminateWitness
public import Audit.EliminateHit

/-! Uniform elimination of a common bounded tuple of parameters. No basis extraction for the common monomials and no choice of a global disjunct are needed. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Eliminate
open Finset Matrix
open scoped Classical
open Local
variable {v r n u : ℕ} {R : Type} [Field R] {Ω : Type*} {Γ : Set (Ω → Prop)}
    {K : Ω → Type} [∀ ω, Field (K ω)] {θ : ∀ ω, R → K ω}
    {σ : ∀ ω, K ω ≃+* K ω} {B : ∀ ω, Row v (K ω)}

theorem lists [NeZero r] (hv : 0<v) (g : Fields Γ θ) (A : Table v r n R)
    (hs : ∀ y, Witness Γ u (fun ω => Test A (B ω) (θ ω) (σ ω (θ ω y)) y)) :
    PolyName.Lists Γ θ σ (length v r n) (cost v r n u) (fun y => list A y) := by
  refine ⟨fun y => small_list A y,fun y _ => nonzero A y,fun y _ => small_degree A y,?_⟩
  intro y
  have h₁ := Witness.each (variable_test g A hs y)
  have h₂ := Witness.each (fun c : Choices v n => witness g (rows A y c.1) c.2)
  rw [Fintype.card_fin] at h₁
  exact (h₁.both h₂).map fun ω h => hit hv A y (B ω) (θ ω) (σ ω (θ ω y)) h.1 h.2

end Turaudit.Eliminate
