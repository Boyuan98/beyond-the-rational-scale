module

public import Audit.MassLimsup
public import Audit.CleanEstimates

/-! The output retains a copy into the original graph. Any fixed threshold T at least two is allowed, including T=2. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Mass
open SimpleGraph Finset Glue Filter Real Core
open scoped Classical
universe u v w
variable {P : Type u} {L : Type v} [Fintype P] [Fintype L] {a k T : ℕ}
    {I : P → L → Prop}

theorem Law.draw (law : Law.{u,v} k) (hk : 10^40<k) (ha : R0.Legal a)
    (hl : a+1=2*k) (e : Edge I) (hT : 2≤T) :
    ∀ᶠ n in atTop, Draw (final (triple (small ha)) I) (numbered (Inc.graph I)) k T n := by
  let B := small ha
  filter_upwards [law a ha hl P L I e,LossPower.from_mass hk ha hl (4*avoidSize B I) T,
    eventually_big (avoidSize B I) (alpha_bounds (k:=k) (by omega)).1,
    eventually_gt_atTop 0] with n mass few big hn
  apply draw_of_estimates B e hn big _ few
  intro G hfree hb hd
  exact (Nat.cast_le.mpr (antitone G hT)).trans_lt (mass G hfree hb hd)

theorem Law.every_host (law : Law.{u,v} k) (hk : 10^40<k) (ha : R0.Legal a)
    (hl : a+1=2*k) (e : Edge I) (hc : (Inc.graph I).Connected) (hT : 2≤T) :
    ∀ᶠ n in atTop, SubgraphBound.{w} (final (triple (small ha)) I)
      (numbered (Inc.graph I)) k T n := by
  filter_upwards [law.draw hk ha hl e hT,eventually_gt_atTop 0] with n h hn
  exact h.general (final_shape _ _ hc e) hn

end Turaudit.Mass
