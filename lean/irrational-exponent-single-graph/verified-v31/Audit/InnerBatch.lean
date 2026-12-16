module

public import Audit.InnerInput

/-! Assemble all three families of requests simultaneously. The header and every arithmetic witness come from a single observation in each batch. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Inner
open Finset Local Readout
open scoped Classical
variable {k b : ℕ} {L : Type} [Field L]
    {Ω : Type*} {Γ : Set (Ω → Prop)} {A : Ω → Lab k}
    {φ : ∀ ω, L → (A ω).L}
variable [Fintype L] {D : Data L} (g : Test D Γ A φ) (hc : Cons Γ (budget k))
include g hc

theorem Test.batch (hs : Fintype.card L < D.S.card^2) :
    ∃ e : L ≃+* L, Accepts k (D.table e) (required k) := by
  obtain ⟨e,he⟩ := g.extend hc hs
  refine ⟨e,accepts ?_⟩
  intro F Y X hf hy hx
  have hF := join_witnesses F (fun f ω => f.holds (φ ω)) (fun f _ => g.laws f)
  have hY := join_witnesses Y (fun y ω => (A ω).t.σ (φ ω y)=φ ω (e y))
    (u:=18) (fun y _ => he y)
  have hX := join_witnesses X (fun x ω => HasRow D (A ω) (φ ω) x.val)
    (fun x _ => g.row _ x.property)
  obtain ⟨ω,H,F',Y',X'⟩ := (g.head.both (hF.both (hY.both hX))).realize hc
    (by unfold budget;omega)
  exact ⟨⟨A ω,φ ω,H⟩, F', Y', X'⟩

end Turaudit.Inner
