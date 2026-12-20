module

public import Audit.SmallScales

/-! The pivot configuration needs only upper projection budgets and a lower total mass. No pointwise lower bound on the final pair frequencies is assumed. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Small
open Finset SimpleGraph Pairing Filter PowScale Real Topology
open scoped Classical
variable {X : ℕ → Type*} [∀ i, Fintype (X i)] {b : Base}
    {L : ∀ i, Finset (Single (X i))} {D R B Y F g m K H Z : ℕ → ℕ} {r d k h z : ℝ}

structure Pivot (b : Base) (L : ∀ i, Finset (Single (X i)))
    (D R B Y F g m : ℕ → ℕ) (r d : ℝ) : Prop where
  physical : ∀ᶠ i in atTop, Shape (L i) (D i) ∧ Closed (L i) (m i) ∧ Cap (X i) (m i) (g i)
  cards : ∀ᶠ i in atTop, (locations (L i) Low.Step.z).card ≤ R i ∧
    (∀ c, (locations (L i) (row c)).card ≤ R i) ∧
    (∀ c, Few (L i) (joint c) (B i)) ∧ Few (L i) across (Y i) ∧ Few (L i) Low.Step.z (F i)
  count : Rate b (fun i => (L i).card) 2
  incidences : ∀ c, UpperRate b (fun i => (locations (L i) (joint c)).card) (3/2)
  opposite : UpperRate b (fun i => (locations (L i) across).card) (2-d)
  choices : UpperRate b D r
  rows : UpperRate b R 1
  pairs : UpperRate b B (1/2)
  acrossSize : UpperRate b Y d
  degree : UpperRate b F 1
  slow : UpperRate b g 0

theorem Pivot.retained (p : Pivot b L D R B Y F g m r d)
    (hm : Margins r d k h z) (hk : Rate b K k) :
    LowerRate b (fun i => (screen (L i) (K i)).card) 2 := by
  have hs := (p.incidences false).sum (p.incidences true) (d:=3/2) le_rfl le_rfl
  exact p.count.lo.keep (Eventually.of_forall fun _ => screen_count _ _) (hs.mul hk.hi)
    (by linarith only [hm.small])

theorem Pivot.intersections (p : Pivot b L D R B Y F g m r d)
    (hm : Margins r d k h z) (hk : Rate b K k) (hz : Rate b Z z) :
    LowerRate b (fun i => (large (L i) (K i) (Z i)).card) (2+d) := by
  have hp : LowerRate b (fun i => (paired (L i) (K i)).card) (2+d) := by
    apply ((p.retained hm hk).pow 2).div _ p.opposite (by push_cast;linarith)
    exact Eventually.of_forall fun _ => paired_lower _ _
  have hd : LowerRate b (fun i => (links (L i) (K i)).card) (2+d) := by
    apply hp.keep _ p.count.hi (by linarith only [hm.r0,hm.rd])
    exact p.physical.mono (fun _ hi => no_diag hi.1 _)
  apply hd.keep _ ((p.rows.pow 2).mul (hz.hi.pow 2))
    (by push_cast;linarith only [hm.screen])
  exact p.cards.mono fun _ hi => large_cost hi.1 _ _

end Turaudit.Small
