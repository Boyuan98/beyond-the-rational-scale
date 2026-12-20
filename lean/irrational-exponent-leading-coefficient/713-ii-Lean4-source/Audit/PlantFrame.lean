module

public import Audit.PlantIndex

/-! Check all incidences with the four frame lines, including the two special points. Every planted point off the frame is therefore automatically distinct from all early indices. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Plant
open Selector Finset Transport Boards Routing Wire SimpleGraph
open scoped Classical
variable {W A X J P L : Type*} {n : ℕ}
    {D : Specs n A X} {t : Wire.Forest X J P L}
    {k : Stable n A X J → W} {a : Option J → W} {b : X ⊕ Option Bool → W} {c : J → W}
    {y : P → W} {r : L → W}
variable [Fintype W] {G : SimpleGraph W} {q K : ℕ} {s : UnitScale}
    {T : Tables s G q} {N b₀ : ℝ}

theorem Distinct.frame (h : Distinct T a b c) (hn : 0<n) (D : Specs n A X)
    (u) (hu : u∈initial) (f) (hf : takes D (stable u) f) :
    G.Adj (assigned n A T a b c u) (T.physical.fr f) := by
  obtain ⟨i,rfl⟩ := all_initial hu
  rw [assigned_put hn]
  rcases i with (_|_)|((_|e)|((x|(_|(_|_)))|e)) <;>
    simp [takes,stable,Plant.put,mainFrame] at hf
  · rcases hf with rfl|rfl|rfl
    · exact T.base.1
    · exact T.base.2.1
    · exact T.base.2.2.1
  · rcases hf with rfl|rfl
    · exact T.base.2.2.2.1
    · exact T.base.2.2.2.2.1
  · subst f; exact Tables.on_frame (h.ax none)
  · subst f; exact Tables.on_frame (h.ax (some e))
  · subst f; exact Tables.on_frame (h.bx (.inl x))
  · subst f; exact Tables.on_frame (h.bx (.inr none))
  · subst f; exact Tables.on_frame (h.bx (.inr (some false)))
  · subst f; exact Tables.on_frame (h.bx (.inr (some true)))
  · subst f; exact Tables.on_frame (h.cx e)

theorem Distinct.apart (h : Distinct T a b c) (hn : 0<n) (D : Specs n A X)
    (hy : ∀ p f, ¬ G.Adj (y p) (T.frame f)) (u) (hu : u∈initial) (p : P) :
    assigned n A T a b c u ≠ y p := by
  intro he
  have hh := h.frame hn D u hu _ (.inl rfl)
  rw [he] at hh
  exact hy p _ hh

end Turaudit.Plant
