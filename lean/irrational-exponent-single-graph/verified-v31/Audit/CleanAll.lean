module

public import Audit.Parts
public import Audit.CleanWitness

/-! Literal host and conclusion of the cleaning proposition for ordinary graphs. The threshold can be chosen independently after F. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Core
open SimpleGraph Finset Glue Filter Real
open scoped Classical
universe u v w
variable {V : Type u} {W : Type v} {F : SimpleGraph W} {H : SimpleGraph V} {k n T : ℕ}

def Ordinary (F : SimpleGraph W) (H : SimpleGraph V) (k T n : ℕ) : Prop :=
  ∀ (Z : Type w) [Fintype Z] (J : SimpleGraph Z) (E : ℝ), Fintype.card Z ≤ n →
    (n:ℝ)^(alpha k) ≤ E → E/4 ≤ (edges J:ℝ) → F.Free J → J.IsBipartite →
    (∀ x, J.degree x ≤ Cap.cap n (degreePower k)) →
    ∃ v : ℕ, ∃ G : SimpleGraph (Fin v), G ⊑ J ∧ H.Free G ∧ G.IsBipartite ∧ v ≤ n ∧
      E/16 ≤ (edges G:ℝ) ∧ (∀ x, E/(8*n) ≤ G.degree x) ∧
      (∀ x, G.degree x ≤ Cap.cap n (degreePower k)) ∧
      (heavy G T:ℝ) < (Real.sqrt n)^(4-delta k)

theorem SubgraphBound.transfer [Fintype W] {m : ℕ} {Q : SimpleGraph (Fin m)}
    (h : SubgraphBound.{w} F Q k T n) (s : Q ⊑ H) :
    Ordinary.{u,0,w} (numbered F) H k T n := by
  intro Z _ J E hc he he' hf hb hd
  obtain ⟨v,G,hg,he'',hv,hq,hb',_,hm,hu,hmass⟩ :=
    h Z J E hc he he' (free_numbered.mp hf) hb hd
  exact ⟨v,G,hg,fun e => hq (s.trans e),hb',hv,he'',hm,hu,hmass⟩

def ForcesInPlanes (F : SimpleGraph W) (H : SimpleGraph V) : Prop :=
  ∀ (K Y P L : Type) [Field K] [AddCommGroup Y] [Module K Y] [FiniteDimensional K Y]
    (I : P → L → Prop) (r : PG.Reps K Y P L), Module.finrank K Y=3 →
    (∀ p l, I p l ↔ PG.onLine r p l) → F ⊑ Inc.graph I → H ⊑ Inc.graph I

theorem forces_in_planes (c : H.Coloring (Fin 2)) (hc : H.Connected)
    (e : Edge (Inc.relation c)) {a : ℕ} (ha : R0.Legal a) [Fintype V] :
    ForcesInPlanes (numbered (final (triple (small ha)) (Inc.relation c))) H := by
  intro K Y P L _ _ _ _ I r dim hall hf
  have h := (Inc.parts c).connected_iff.mpr hc
  have hf' := (show _ ⊑ _ from ⟨(iso _).toCopy⟩).trans hf
  exact (show H ⊑ Inc.graph (Inc.relation c) from ⟨(Inc.parts c).symm.toCopy⟩).trans
    (force _ (triple_forces _ (small_forces ha)) (triple_forces _ (small_forces ha))
      h e.val.1 r dim hall hf')

end Turaudit.Core
