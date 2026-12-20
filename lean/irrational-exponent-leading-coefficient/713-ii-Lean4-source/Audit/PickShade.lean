module

public import Audit.PickInject

/-! One colouring across all centres and all bases. A red blocking-set member must be the single designated witness of its own step. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Pick
open Finset SimpleGraph Cubic Rect Steps High Pairing
open scoped Classical
variable {W : Type*} [Fintype W] {D : Board W W} {G : SimpleGraph W} {A : Finset (W × W)}
    {Γ : Finset (Square W)} {L : W → W → Finset (W × W)}
    {B g q K n : ℕ} {v i : W} {hn : R0.Legal n}
variable {u : Step W} {S : Finset (Step W)} {χ : W → Low.Tint}

omit [Fintype W] in
theorem output (hs : Low.shading hn G K (point u) (move u) χ) :
    Shield hn G K (Low.paint χ) (Low.red χ) u := by
  have hr (a : Option Bool) : χ (segment u a)=some (.inl a) := by
    rw [← (lookup_row u a).1]
    exact hs.1 (.inl a)
  have hc (a : Option Bool) : χ (point u a)=some (.inr (some a)) := hs.1 (.inr (some a))
  have hw : χ u.i=some (.inr none) := hs.1 (.inr none)
  refine ⟨?_,?_,?_,?_,?_,?_,hs.2⟩
  · intro a; simp [Low.paint,hr]
  · intro a; simp [Low.paint,hc]
  · simp [Low.paint,hw]
  · intro a; simp [Low.red,hr]
  · intro a; simp [Low.red,hc]
  · simp [Low.red,hw]

theorem palette (h : Menus D Γ L B g A q) (hg : Inside G (tableOf D))
    (hu : ∀ u ∈ S, Action L u ∧ Safe hn G K u) :
    ∃ T ⊆ S, S.card ≤ T.card*8^(K+7) ∧ ∃ C red, ∀ u ∈ T, Shield hn G K C red u := by
  have hh (u : Step W) (he : u ∈ S) :
      FinCount.localRequest (Low.shading hn G K (point u) (move u)) (K+7) := by
    obtain ⟨ha,hs⟩ := hu _ he
    apply Low.force_shade hn (controlled hs.2.2.1) _ (injective h hg ha hs)
    intro a
    obtain ⟨k,hk⟩ := Rich.uses (columns u) a
    rw [lookup,hk]
    exact fun x => hs.2.2.2 ⟨k,x⟩
  obtain ⟨χ,hχ⟩ := FinCount.colour S (fun u => Low.shading hn G K (point u) (move u)) hh
  rw [Low.colours] at hχ
  exact ⟨_,filter_subset _ _,hχ,_,_,fun _ he => output (mem_filter.mp he).2⟩

end Turaudit.Pick
