module

public import Audit.LocalInclude

/-! Returning to the original condition language. A larger assignment family is not needed for any of the arithmetic selections. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Local
open Finset Symbols
open scoped Classical
variable {Ω : Type*} {Γ Δ : Set (Ω → Prop)} {u b : ℕ}

theorem base_stage (Γ : Set (Ω → Prop)) (hu : 1≤u) : Γ ⊆ stage Γ u :=
  fun _ hp => old hp hu

theorem Cons.subset (h : Cons Δ b) (hs : Γ ⊆ Δ) : Cons Γ b :=
  fun S hS hc => h S (hS.trans hs) hc

theorem Cons.back (h : Cons Δ (b*u)) (hw : ∀ P∈Γ, Witness Δ u P) : Cons Γ b :=
  (h.stage (le_refl _)).subset (fun _ hp => hw _ hp)

theorem Cons.pull {I : Type*} (P : I → Ω → Prop) (h : Cons Δ (b*u))
    (hs : Γ ⊆ Δ) (hu : 1≤u) (hp : ∀ i, Witness Δ u (P i)) :
    Cons (Γ ∪ Set.range P) b := by
  apply h.back
  rintro p (h|⟨i,rfl⟩)
  · exact old (hs h) hu
  exact hp i

theorem Cons.undo {I : Type*} (P : I → Ω → Prop)
    (h : Cons (Local.stage Γ u ∪ Set.range P) b) (hu : 1≤u) :
    Cons (Γ ∪ Set.range P) b :=
  h.subset (Set.union_subset_union (base_stage Γ hu) (Set.Subset.refl _))

end Turaudit.Local
