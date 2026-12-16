module

public import Audit.RoutePlan
public import Audit.Assemble

/-! Every sufficiently large clean host yields an actual labelling, including the diagonal, and proper routes for the fixed graph. The order threshold is uniform in all host choices. -/
@[expose] public section
set_option autoImplicit false
set_option exponentiation.threshold 50000
noncomputable section
namespace Turaudit.Routing
open Selector Finset Transport Matching Boards Real Filter
open scoped Classical
open SimpleGraph
variable {A X J P L : Type*} [Fintype A] [Fintype X] {d k : ℕ}

abbrev Values {W : Type*} [Fintype W] {G : SimpleGraph W} {q : ℕ} {s : UnitScale}
    (T : Tables s G q) (K : ℕ) (N : ℝ) := ↥(starts T K N)

abbrev comp {W : Type*} [Fintype W] {G : SimpleGraph W} {q : ℕ} {s : UnitScale}
    (T : Tables s G q) (K : ℕ) (N : ℝ) :=
  Wire.comparable (alphabet T K N (starts T K N)) K

theorem host (hk : 10^40 < k) (D : Specs d A X) (t : Wire.Forest X J P L) (K : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ h : ℝ, (n:ℝ)^minPower k ≤ h →
      ∀ (v : ℕ) (G : SimpleGraph (Fin v)) (Z : Type*) [Fintype Z] (H : SimpleGraph Z),
      H.Connected → CleanHost (Core.numbered H) k 2 n h G →
      H.Free (Inc.graph G.Adj) ∧
      ∃ (s : UnitScale) (q : ℕ) (T : Tables s G q),
        Ranges (Real.sqrt n) (eta k) (delta k) s q ∧ Data s G q ∧
        Prepared D t T K (Real.sqrt n) (delta k) ∧
        Nonempty (Plan (comp T K (Real.sqrt n)) (Real.sqrt n)) := by
  have hx := Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [Matching.host hk D t K,hx.eventually large] with n hn he
  intro h hh v G Z _ H hc hg
  obtain ⟨ho,s,q,T,hw,hd,hp,hu⟩ := hn h hh v G Z H hc hg
  refine ⟨ho,s,q,T,hw,hd,hp,he.plan ?_ ?_ hu⟩
  · rw [Fintype.card_coe]
    exact hp.left
  · rw [Fintype.card_coe]
    exact right_bound hp.bounds sub_starts

end Turaudit.Routing
