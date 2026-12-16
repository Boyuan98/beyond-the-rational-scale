module

public import Audit.SmallClose

/-! Before selection there may still be several witnesses for the same three points. Charge the loss to the actual triple codegree. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Small
open Finset SimpleGraph Pairing Filter PowScale Real Topology
open scoped Classical
variable {W : Type*} [Fintype W] {n K m D : ℕ} {hn : R0.Legal n}
    {G : SimpleGraph W} {A : Slot → W} {L P : Finset (Single W)} {τ : Slot → Slot}
variable {R Z : ℕ}

def trace3 (e : Single W) := (e.z,e.r)

structure Raw (hn : R0.Legal n) (G : SimpleGraph W) (K D R Z : ℕ) (L : Finset (Single W)) : Prop where
  moves : ∃ A, ∀ e ∈ L, Full hn G K A e
  choices : ∀ (w : W) (a : Slot), ∃ T : Finset W, T.card ≤ D ∧
    ∀ e ∈ L, e.w=w → axis a e ∈ T
  pos : 0<D
  axes : ∀ a, (locations L (axis a)).card ≤ R
  repeats : Few L trace3 Z

theorem Raw.select (h : Raw hn G K D R Z L) (hl : n+1=2*(m+1)) :
    ∃ T ⊆ L, L.card ≤ Z*cost K*T.card ∧ Shape T D ∧ Closed T m := by
  obtain ⟨A,hh⟩ := h.moves
  obtain ⟨P,hp,hc,hi⟩ := representatives L trace3
  obtain ⟨T,ht,he,hu⟩ := close hl (fun t hv => hh t (hp hv))
  have hs := ht.trans hp
  refine ⟨T,hs,?_,⟨?_,?_,h.pos⟩,hu⟩
  · have hx := h.repeats.size
    rw [← hc,mul_comm] at hx
    rw [mul_assoc]
    exact hx.trans (Nat.mul_le_mul_left _ he)
  · exact fun _ hs' _ ht' hz hr => hi (ht hs') (ht ht') (Prod.ext hz hr)
  · intro w a
    obtain ⟨B,hb,hb'⟩ := h.choices w a
    exact ⟨B,hb,fun e hh' => hb' _ (hs hh')⟩

end Turaudit.Small
