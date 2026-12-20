module

public import Audit.Rate

/-! Choice over varying finite spaces, with no constraint on irrelevant early indices. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.PowScale
open Filter Real Topology
open scoped Classical
theorem selectEventually {X : ℕ → Sort*} [∀ i, Nonempty (X i)] {P : (i : ℕ) → X i → Prop}
    (h : ∀ᶠ i in atTop, ∃ x, P i x) :
    ∃ f : ∀ i, X i, ∀ᶠ i in atTop, P i (f i) := by
  have hh (i : ℕ) : ∃ x, (∃ y, P i y) → P i x := by
    by_cases he : ∃ y, P i y
    · exact ⟨he.choose,fun _ => he.choose_spec⟩
    · exact ⟨Classical.choice (inferInstance : Nonempty (X i)),fun hh => (he hh).elim⟩
  choose f hf using hh
  exact ⟨f,h.mono (fun i hi => hf i hi)⟩

end Turaudit.PowScale
