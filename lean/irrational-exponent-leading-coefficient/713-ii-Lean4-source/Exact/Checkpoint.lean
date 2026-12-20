module

public import Exact.Lower
public import Audit.IrrationalSharp

/-! The exact all-orders lower coefficient for a single graph with the v31 upper bound. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Exact
open SimpleGraph Filter Topology
open scoped Classical


theorem checkpoint : ∀ᶠ k : ℕ in atTop, Admissible k →
    ∃ (m : ℕ) (F : SimpleGraph (Fin m)),
      Shape F ∧ Irrational (alpha k) ∧ Upper (ex F) (alpha k) ∧
        ∀ x : ℝ, x < (alpha k - 1) ^ (alpha k - 1) / alpha k ^ alpha k →
          ∀ᶠ n : ℕ in atTop, x < (extremalNumber n F : ℝ) / (n : ℝ) ^ alpha k := by
  filter_upwards [Mass.eventually_law.{0,0}] with k hl hk
  obtain ⟨f,c,b,h⟩ := Projective.goal hk
  let : NeZero k := ⟨hk.2.1.ne_zero⟩
  obtain ⟨ho,_⟩ := Level.result hk hl h
  exact ⟨_,PlaneModel.fixed hk (Level.same f c) b,
    ho.shape,ho.irrational,ho.upper,level_lower hk f c b⟩

end Turaudit.Exact
