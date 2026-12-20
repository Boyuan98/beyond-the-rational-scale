module

public import Audit.LocalSums

/-! Field tests survive postcomposition by embeddings into arbitrary larger fields. We also record the monotonicity of these tests under budget rescaling. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Local
open Finset Symbols
open scoped Classical
variable {Ω : Type*} {Γ : Set (Ω → Prop)} {u v b : ℕ}
    {L : Type} [Field L] {K : Ω → Type} [∀ ω, Field (K ω)]
    {θ : ∀ ω, L → K ω} {σ : ∀ ω, K ω ≃+* K ω}
variable {F : Ω → Type} [∀ ω, Field (F ω)]
    (g : Fields Γ θ)

include g

theorem Fields.compose (ι : ∀ ω, K ω →+* F ω) :
    Fields Γ (K:=F) (fun ω => ι ω ∘ θ ω) := by
  intro f
  apply (g f).map
  intro ω h
  cases f with
  | zero => exact (congrArg (ι ω) h).trans (map_zero _)
  | one => exact (congrArg (ι ω) h).trans (map_one _)
  | add x y => exact (congrArg (ι ω) h).trans (map_add _ _ _)
  | mul x y => exact (congrArg (ι ω) h).trans (map_mul _ _ _)
  | ne x y hx => exact (ι ω).injective.ne h

theorem Fields.larger {Δ : Set (Ω → Prop)} (h : Γ ⊆ Δ) :
    Fields Δ θ := fun f => (g f).extend h

theorem Fields.stage (hu : 1≤u) : Fields (Local.stage Γ u) θ :=
  fun f => (g f).unit hu

theorem Fields.restrict {E : Type} [Field E] (ι : E →+* L) :
    Fields Γ (K:=K) (fun ω => θ ω ∘ ι) := by
  intro f
  cases f with
  | zero => simpa [Fact.holds] using g.zero
  | one => simpa [Fact.holds] using g.one
  | add x y => simpa [Fact.holds] using g.add (ι x) (ι y)
  | mul x y => simpa [Fact.holds] using g.mul (ι x) (ι y)
  | ne x y h => exact g.ne (ι.injective.ne h)

end Turaudit.Local
