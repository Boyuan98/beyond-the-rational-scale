module

public import Audit.MassLaw
public import Audit.SameGraph

/-! The full cleaning conclusion with the paper threshold. Its inputs are the fixed incidence relation and the legal gadget length. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Mass
open Finset SimpleGraph Rect Cubic Filter PowScale Real Topology
open scoped Classical
universe u v
variable {P : Type u} {L : Type v} [Fintype P] [Fintype L]
    {a k : ℕ} {ha : R0.Legal a} {I : P → L → Prop} {R : Relation}

theorem Law.mass (h : Law.{u,v} k) (ha : R0.Legal a) (hl : a+1=2*k) (e : Glue.Edge I) :
    Core.Mass ha I k := by
  filter_upwards [h a ha hl P L I e] with z hz
  intro G E he
  exact (Nat.cast_le.mpr (antitone G (threshold_ge (Glue.small ha) e))).trans_lt
    (hz G he.free he.bip he.upper)

theorem Law.cleaning (h : Law.{u,v} k) (hk : 10^40<k)
    (ha : R0.Legal a) (hl : a+1=2*k) (e : Glue.Edge I) :
    Core.CleanGoal I (Glue.small ha) k :=
  Core.cleaning_of_mass ha I hk hl e (h.mass ha hl e)

theorem Law.upper (h : Law.{u,v} k) (hk : 10^40<k)
    (ha : R0.Legal a) (hl : a+1=2*k) (e : Glue.Edge I) (hc : (Inc.graph I).Connected)
    (hcount : Counting k R) (hp : Core.PlaneGoal I (Glue.small ha) k R) :
    Core.UpperGoal I (Glue.small ha) k :=
  Core.upper_from_mass ha I hk hl e hc hcount hp (h.mass ha hl e)

theorem cleaning :
    ∀ᶠ k : ℕ in atTop, ∀ (a : ℕ) (ha : R0.Legal a), a+1=2*k →
      ∀ (P : Type u) (L : Type v) [Fintype P] [Fintype L] (I : P → L → Prop),
        Glue.Edge I → Core.CleanGoal I (Glue.small ha) k := by
  filter_upwards [eventually_law.{u,v},eventually_gt_atTop (10^40)] with k h hk
  intro a ha hl P L _ _ I e
  exact h.cleaning hk ha hl e

theorem choose (K : ℕ) : ∃ k, K<k ∧ Admissible k ∧ Law.{u,v} k := by
  obtain ⟨T,hT⟩ := eventually_atTop.mp eventually_law.{u,v}
  obtain ⟨k,hp,hh,hmod⟩ := choose_k (max K (max T (10^40)))
  exact ⟨k,by omega,⟨by omega,hp,hmod⟩,hT k (by omega)⟩

end Turaudit.Mass
