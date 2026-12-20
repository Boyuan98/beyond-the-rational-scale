module

public import Audit.CleanDraw
public import Audit.CleanAll

/-! The graph H can be any connected finite bipartite graph with an edge. The proof chooses one F before n, simultaneously for every T ≥ 2. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Mass
open SimpleGraph Finset Glue Filter Real Core
open scoped Classical
universe u w

theorem proposition :
    ∀ᶠ k : ℕ in atTop, ∀ (V : Type u) [Fintype V] (H : SimpleGraph V),
      H.Connected → H.IsBipartite → (∃ x y, H.Adj x y) →
      ∃ (m : ℕ) (F : SimpleGraph (Fin m)), Shape F ∧ ForcesInPlanes F H ∧
      ∀ᶠ n in atTop, ∀ T : ℕ, 2≤T → Ordinary.{u,0,w} F H k T n := by
  filter_upwards [eventually_law.{u,u},eventually_gt_atTop (10^40)] with k law hk
  intro V _ H hc hb he
  obtain ⟨c⟩ := hb
  obtain ⟨e⟩ := Inc.has_edge c he
  let ha := Wire.legal_of_k k (by omega)
  have hcon := (Inc.parts c).connected_iff.mpr hc
  have hq : numbered (Inc.graph (Inc.relation c)) ⊑ H :=
    ⟨(Inc.parts c).toCopy.comp (iso _).symm.toCopy⟩
  refine ⟨_,numbered (final (triple (small ha)) (Inc.relation c)),
    shape_numbered (final_shape _ _ hcon e),forces_in_planes c hc e ha,?_⟩
  filter_upwards [Law.every_host.{u,u,w} law hk ha (by omega) e hcon (le_refl 2)] with n hn
  intro T hT Z _ J E hz hex he hf hb hd
  obtain ⟨v,G,hg,hfree,hb',hv,he',hm,hu,hs⟩ :=
    hn.transfer hq Z J E hz hex he hf hb hd
  exact ⟨v,G,hg,hfree,hb',hv,he',hm,hu,(Nat.cast_le.mpr (antitone G hT)).trans_lt hs⟩

theorem paper_threshold :
    ∀ᶠ k : ℕ in atTop, ∀ (V : Type u) [Fintype V] (H : SimpleGraph V),
      H.Connected → H.IsBipartite → (∃ x y, H.Adj x y) →
      ∃ (m : ℕ) (F : SimpleGraph (Fin m)), Shape F ∧ ForcesInPlanes F H ∧
      ∀ᶠ n in atTop, Ordinary.{u,0,w} F H k (1000*m) n := by
  filter_upwards [proposition.{u,w}] with k hk
  intro V _ H hc hb he
  obtain ⟨m,F,hf,hs,hh⟩ := hk V H hc hb he
  have hp : 0 < m := by obtain ⟨x⟩ := hf.1.nonempty; exact Nat.zero_lt_of_lt x.isLt
  exact ⟨m,F,hf,hs,hh.mono fun n hn => hn (1000*m) (by omega)⟩

end Turaudit.Mass
