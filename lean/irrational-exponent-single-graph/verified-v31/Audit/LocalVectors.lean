module

public import Audit.LocalSums
public import Audit.VectorCost

/-! Costs for transporting vectors and a dot product through one assignment. Names of untested coordinates carry no constraints. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Local
open Finset Symbols
open scoped Classical
variable {Ω : Type*} {Γ : Set (Ω → Prop)} {u v b : ℕ}
    {L : Type} [Field L] {K : Ω → Type} [∀ ω, Field (K ω)]
    {θ : ∀ ω, L → K ω} {σ : ∀ ω, K ω ≃+* K ω}
open Vectors Matrix

variable (g : Fields Γ θ)
include g

theorem Fields.dot (x y : Vec L) :
    Witness Γ 7 (fun ω => θ ω (x ⬝ᵥ y)=via (θ ω) x ⬝ᵥ via (θ ω) y) := by
  have h := (g.sum univ (fun i => x i*y i)).both
    (Witness.each (fun i => g.mul (x i) (y i)))
  rw [card_univ,Fintype.card_fin] at h
  exact h.map fun _ hw => hw.1.trans (sum_congr rfl fun i _ => hw.2 i)

theorem Fields.smul (s : L) (x : Vec L) :
    Witness Γ 3 (fun ω => via (θ ω) (s • x)=θ ω s • via (θ ω) x) := by
  have h := Witness.each (fun i => g.mul s (x i))
  rw [Fintype.card_fin] at h
  exact h.map fun _ hw => funext hw

theorem Fields.rel {x y : Vec L} (h : Rel x y) :
    Witness Γ 5 (fun ω => Rel (via (θ ω) x) (via (θ ω) y)) := by
  obtain ⟨s,hs,rfl⟩ := h
  exact ((g.nz hs).both (g.smul s y)).map fun _ hw => ⟨_,hw⟩

end Turaudit.Local
