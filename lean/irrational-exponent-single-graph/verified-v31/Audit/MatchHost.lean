module

public import Audit.MatchAll

/-! The ordinary clean host now supplies both the private choices and the full set of comparisons of §8.3. No local model or algebraic assumption appears. -/
@[expose] public section
set_option autoImplicit false
set_option exponentiation.threshold 50000
noncomputable section
namespace Turaudit.Matching
open Finset Pairing Transport
open scoped Classical
open Selector SimpleGraph Filter Real Boards
variable {A X J P L : Type*} [Fintype A] [Fintype X] {d k : ℕ}

theorem host (hk : 10^40 < k) (D : Specs d A X) (t : Wire.Forest X J P L) (K : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ h : ℝ, (n:ℝ)^minPower k ≤ h →
      ∀ (v : ℕ) (G : SimpleGraph (Fin v)) (Z : Type*) [Fintype Z] (H : SimpleGraph Z),
      H.Connected → CleanHost (Core.numbered H) k 2 n h G →
      H.Free (Inc.graph G.Adj) ∧
      ∃ (s : UnitScale) (q : ℕ) (T : Tables s G q),
        Ranges (Real.sqrt n) (eta k) (delta k) s q ∧ Data s G q ∧
        Prepared D t T K (Real.sqrt n) (delta k) ∧
        Complete (Wire.comparable (alphabet T K (Real.sqrt n) (starts T K (Real.sqrt n))) K)
          (Real.sqrt n) := by
  have hx := Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [Transport.host hk D t K,hx.eventually (window K)] with n hn he
  intro h hh v G Z _ H hc hg
  obtain ⟨ho,s,q,T,hw,hd,hp⟩ := hn h hh v G Z H hc hg
  refine ⟨ho,s,q,T,hw,hd,hp,complete he ?_ ?_⟩
  · rw [Fintype.card_coe]
    exact right_bound hp.bounds sub_starts
  · exact fun θ hl hu i => (he θ hl hu).supply hp.safe hp.bounds hp.many sub_starts i

end Turaudit.Matching
