module

public import Audit.MatchCover

/-! Apply both the matching and its repeated extraction on the same set, simultaneously in the two tables and all admissible exponents. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Matching
open Finset Pairing Transport
open scoped Classical
open Selector Filter Real Boards
variable {V : Type*} {E F Y : Finset (V × V)} {N θ : ℝ} {K : ℕ}
    {C : Comp V} {i : Bool} {D : Finset (Finset (V × V))}

structure Complete (C : Comp V) (N : ℝ) : Prop where
  obtain_one : ∀ θ : ℝ, epsilon ≤ θ → θ<1/300 → ∀ i, Supply C i N θ
  decompose : ∀ θ : ℝ, epsilon ≤ θ → θ<1/300 → ∀ i, ∀ E : Finset (V × V), off E →
    ∃ D, Pack C i N θ E D ∧ (D.card:ℝ) ≤ coverSize N θ ∧
      ((E \ covered D).card:ℝ) < needSize N θ

theorem Window.limit (h : Window N θ K) :
    (topSize N θ)^2 ≤ coverSize N θ*matchSize N θ := by
  unfold topSize coverSize matchSize
  rw [← rpow_mul_natCast h.pos.le,← rpow_add h.pos]
  exact rpow_le_rpow_of_exponent_le h.one.le (by push_cast;linarith [h.small])

theorem complete [Fintype V] (h : ∀ θ, epsilon ≤ θ → θ<1/300 → Window N θ K)
    (hv : (Fintype.card V:ℝ) ≤ high N)
    (hs : ∀ θ, epsilon ≤ θ → θ<1/300 → ∀ i, Supply C i N θ) : Complete C N := by
  refine ⟨hs,?_⟩
  intro θ he ht i E ho
  have hh := h θ he ht
  have hp : 0 < matchSize N θ := rpow_pos_of_pos hh.pos _
  obtain ⟨D,hd,hf⟩ := (hs θ he ht i).pack hp ho
  exact ⟨D,hd,(mul_le_mul_iff_left₀ hp).mp
    (hd.count.trans ((pair_bound E (hv.trans hh.top_le)).trans hh.limit)),hf⟩

end Turaudit.Matching
