module

public import Audit.QETablePaid

/-! Common bounded parameters and a finite definable output imply the exact vector system required for determinant elimination. All sizes are fixed before local consistency. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.QE
open Finset Polynomial
open scoped Classical
open Local
universe u
variable {I J : Type} {P : Query I J}

theorem Regular.vectors (h : Regular P) :
    ∃ (v r n d : ℕ), 0<v ∧ 0<r ∧
    ∀ {Ω : Type u} {Γ : Set (Ω → Prop)}
      {R : Type} [Field R] {K : Ω → Type} [∀ ω, Field (K ω)]
      {θ : ∀ ω, R → K ω}, Fields Γ θ → ∀ (a : R → J → R) (b : ∀ ω, I → K ω)
      (z : ∀ ω, R → K ω) (m : ℕ),
      (∀ y, Witness Γ m (fun ω => Realized P (b ω) (θ ω ∘ a y) (z ω y))) →
      ∃ (A : Eliminate.Table v r n R) (B : ∀ ω, Eliminate.Row v (K ω)),
      ∀ y, Witness Γ (m+d) (fun ω => Eliminate.Test A (B ω) (θ ω) (z ω y) y) := by
  obtain ⟨s,hs⟩ := h.output
  obtain ⟨d,hd⟩ := table_paid.{u} s
  refine ⟨_,_,s.card,d,width_pos s,depth_pos s,?_⟩
  intro Ω Γ R _ K _ θ g a b z m hz
  refine ⟨outputRows s a,fun ω => weight (b ω) ∘ item (terms s),?_⟩
  intro y
  exact ((hz y).both (hd g a y)).map fun ω hh =>
    into_table s (b ω) a (θ ω) (z ω y) y (hs (K ω) _ _ _ hh.1) hh.2

end Turaudit.QE
