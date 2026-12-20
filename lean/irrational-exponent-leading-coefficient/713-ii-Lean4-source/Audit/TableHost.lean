module

public import Audit.TableGoal

/-! Pass between numbered forbidden graphs, arbitrary finite bipartite hosts and the actual observation table. A subsequent copy in the incidence representation contradicts the original forbidden-subgraph condition. -/
@[expose] public section
set_option autoImplicit false
set_option exponentiation.threshold 50000
noncomputable section
namespace Turaudit.Boards
open SimpleGraph Finset Filter Wire Real
open scoped Classical
variable {W : Type*} [Fintype W] {G : SimpleGraph W} {D d q : ℕ}
variable {s : UnitScale}
variable {T : Tables s G q} {j l x y a b z : W} {i r : Bool}

theorem Tables.quality {N b : ℝ} (h : Bounds N b T) (hx : x∈T.V) {m : ℕ}
    (hm : (m:ℝ) ≤ N^(1-epsilon)) : Wire.Opt T.physical m T.options T.coords x :=
  Tables.option_ready (T.inside hx) (Nat.cast_le.mp (hm.trans h.privateSize))

theorem Tables.few {N b : ℝ} (h : Bounds N b T) (he : (T.book false).edge x a)
    (hz : Wire.member z (a,x,(T.book false).ink x a)) :
    ((Low.excluded G 2 z (T.physical.line (a,x,(T.book false).ink x a))).card:ℝ) ≤ N^(1-b/2) :=
  (Nat.cast_le.mpr (Tables.charge he hz)).trans h.load

theorem Tables.colours {p : Route W} (hp : p ∈ (T.book i).roads T.X x y) (he : x≠y) :
    Function.Injective (vertices x y p) ∧ Function.Injective ((T.book i).word x y p) ∧
      ∀ u, (T.book i).word x y p u ∈ T.indices (side i) := by
  rcases p with ⟨z,a,b⟩
  exact ⟨Tables.simple hp he,(Latin.road.mp hp).rainbow,Tables.word_role hp⟩

theorem host {k : ℕ} (hk : 10^40<k) :
    ∀ᶠ n : ℕ in atTop, ∀ h : ℝ, (n:ℝ)^minPower k ≤ h →
      ∀ (v : ℕ) (G : SimpleGraph (Fin v)) (Z : Type*) [Fintype Z] (H : SimpleGraph Z),
      H.Connected → CleanHost (Core.numbered H) k 2 n h G →
      H.Free (Inc.graph G.Adj) ∧
      ∃ (s : UnitScale) (q : ℕ) (T : Tables s G q),
        Ranges (Real.sqrt n) (eta k) (delta k) s q ∧ Data s G q ∧
        Bounds (Real.sqrt n) (delta k) T := by
  filter_upwards [tables hk] with n hn
  intro h hh v G Z _ H hc hg
  exact ⟨Inc.no_cover hc hg.2.2.1 (Core.free_numbered.mp hg.2.1),
    hn _ hh _ _ _ _ hg⟩

end Turaudit.Boards
