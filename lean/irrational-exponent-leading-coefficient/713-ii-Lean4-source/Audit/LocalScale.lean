module

public import Audit.LocalFields

/-! Rescaling the consistency budget. All properties having a joint witness of size at most u can be treated as individual conditions at the cost of a factor u. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Local
open Finset Symbols
open scoped Classical
variable {Ω : Type*} {Γ : Set (Ω → Prop)} {u v b : ℕ} {P : Ω → Prop}

def stage (Γ : Set (Ω → Prop)) (u : ℕ) := {P | Witness Γ u P}

theorem Cons.stage (h : Cons Γ b) (hu : v*u≤b) : Cons (Local.stage Γ u) v := by
  intro S hs ht
  have hw : ∀ P∈S, Witness Γ u (id P) := fun _ hp => hs hp
  exact (join_witnesses S id hw).realize h ((Nat.mul_le_mul_right _ ht).trans hu)

theorem Witness.unit (h : Witness Γ u P) (hu : u≤v) : Witness (stage Γ v) 1 P :=
  old (show P∈stage Γ v from h.weaken hu) (by decide)

theorem Witness.expand (h : Witness (stage Γ u) v P) : Witness Γ (v*u) P := by
  obtain ⟨S,hs,ht,h⟩ := h
  have hw : ∀ Q∈S, Witness Γ u (id Q) := fun _ hq => hs hq
  exact ((join_witnesses S id hw).weaken (Nat.mul_le_mul_right _ ht)).map h

end Turaudit.Local
