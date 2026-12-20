module

public import Audit.EliminateTable

/-! All the selected minors can be named in a single test per input. The size is fixed before a desired level of consistency is chosen. -/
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
variable (g : Fields Γ θ) (A : Table v r n R)
include g

def checks (v r : ℕ) := 1+1+Fintype.card (Pick v r)*detCost v

theorem witness [NeZero r] (M : Rows v r R) (t : Tag v) :
    Witness Γ (checks v r) (fun ω => PolyName.via (θ ω) (polynomial (augmented t M)) =
      polynomial (augmented t (named (θ ω) M))) := by
  have h := Witness.each (fun i => g.det (atChoice (augmented t M) i))
  apply ((g.zero.both g.one).both h).map
  intro ω hw
  rw [named_poly hw.1.1 _ hw.2,named_padding hw.1.1 hw.1.2]

def cost (v r n u : ℕ) := v*(1+(r+1)^v+u)+Fintype.card (Choices v n)*checks v r

theorem variable_test (hs : ∀ y, Witness Γ u
    (fun ω => Test A (B ω) (θ ω) (σ ω (θ ω y)) y)) (y : R) (i : Fin v) :
    Witness Γ (1+(r+1)^v+u)
      (fun ω => Test A (B ω) (θ ω) ((σ ω (θ ω y))^power r i) (y^power r i)) := by
  have he : power r i≤(r+1)^v :=
    Nat.pow_le_pow_right (Nat.succ_pos r) i.isLt.le
  apply (((g.pow y (power r i)).weaken (Nat.add_le_add_left he 1)).both
    (hs (y^power r i))).map
  intro ω h
  have he' := h.2
  rw [h.1,map_pow] at he'
  exact he'

end Turaudit.Eliminate
