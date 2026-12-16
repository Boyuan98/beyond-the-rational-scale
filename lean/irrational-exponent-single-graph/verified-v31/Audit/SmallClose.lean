module

public import Audit.SmallColour

/-! Successive colourings for the six orders; no independence between colourings is required. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Small
open Finset SimpleGraph Pairing Filter PowScale Real Topology
open scoped Classical
variable {W : Type*} [Fintype W] {n K m D : ℕ} {hn : R0.Legal n}
    {G : SimpleGraph W} {A : Slot → W} {L P : Finset (Single W)} {τ : Slot → Slot}

def orders := (univ : Finset (Slot → Slot)).filter Function.Injective

theorem mem_orders : τ ∈ orders ↔ Function.Injective τ := by simp [orders]

theorem shut_orders (hl : n+1=2*(m+1)) (h : ∀ e ∈ L, Full hn G K A e)
    {U : Finset (Slot → Slot)} (hu : U ⊆ orders) :
    ∃ T ⊆ L, L.card ≤ (8^(K+7))^U.card*T.card ∧ ∀ τ ∈ U, Shut (permute τ T) m := by
  induction U using Finset.induction_on with
  | empty => exact ⟨L,Subset.rfl,by simp,by simp⟩
  | @insert τ U ht ih =>
    obtain ⟨P,hp,hh,hc⟩ := ih ((subset_insert _ _).trans hu)
    obtain ⟨T,hs,he,hs'⟩ := shut_order hl (fun e hu' => h e (hp hu'))
      (mem_orders.mp (hu (mem_insert_self τ U)))
    refine ⟨T,hs.trans hp,?_,?_⟩
    · rw [card_insert_of_notMem ht,pow_succ,mul_assoc]
      exact hh.trans (Nat.mul_le_mul_left _ he)
    · intro σ hσ
      rcases mem_insert.mp hσ with rfl|hσ
      · exact hs'
      · exact (hc σ hσ).sub (image_mono _ hs)

def cost (K : ℕ) := (8^(K+7))^orders.card

theorem close (hl : n+1=2*(m+1)) (h : ∀ e ∈ L, Full hn G K A e) :
    ∃ T ⊆ L, L.card ≤ cost K*T.card ∧ Closed T m := by
  obtain ⟨T,hs,hc,ht⟩ := shut_orders hl h (Subset.rfl : orders ⊆ orders)
  exact ⟨T,hs,hc,fun τ hτ => ht τ (mem_orders.mpr hτ)⟩

end Turaudit.Small
