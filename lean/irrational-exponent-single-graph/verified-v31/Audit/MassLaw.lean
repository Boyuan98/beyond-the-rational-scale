module

public import Audit.MassSequence

/-! The quantifier order of §11.3. One eventual parameter threshold covers every finite input incidence relation with at least one edge. The host threshold may depend on the entire fixed input. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Mass
open Finset SimpleGraph Rect Cubic Filter PowScale Real Topology
open scoped Classical
universe u v

def Law (k : ℕ) := ∀ (a : ℕ) (ha : R0.Legal a), a+1=2*k →
  ∀ (P : Type u) (L : Type v) [Fintype P] [Fintype L] (I : P → L → Prop),
    Glue.Edge I → Bound ha I k

theorem eventually_law : ∀ᶠ k : ℕ in atTop, Law.{u,v} k := by
  by_contra hh
  have ht : ∀ i : ℕ, ∃ (k a : ℕ) (ha : R0.Legal a) (P : Type u) (L : Type v)
      (_ : Fintype P) (_ : Fintype L) (I : P → L → Prop) (z : ℕ) (G : SimpleGraph (Fin z)),
      i<k ∧ Instance ha I k z G := by
    intro i
    have hf : ∃ k, i+10^40<k ∧ ¬Law.{u,v} k := by
      by_contra! hn
      exact hh ((eventually_gt_atTop (i+10^40)).mono hn)
    obtain ⟨k,hk,hk'⟩ := hf
    unfold Law at hk'
    push Not at hk'
    obtain ⟨a,ha,hl,P,L,fp,fl,I,e,hb⟩ := hk'
    obtain ⟨z,G,hg⟩ := realize (by omega : 10^40<k) hl e hb
    exact ⟨k,a,ha,P,L,fp,fl,I,z,G,by omega,hg⟩
  choose k a ha P L fp fl F z G hi hg using ht
  have hk : Tendsto k atTop atTop := tendsto_atTop_mono (f:=id) (fun i => (hi i).le) tendsto_id
  exact no_sequence hk hg

end Turaudit.Mass
