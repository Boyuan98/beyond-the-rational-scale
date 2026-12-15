import KWZ.AllEven
import KWZ.Degenerate
import KWZ.Biconnected
import KWZ.FurediLower

/-!
# Theorem 1.2
The two graph-theoretic properties are written directly in terms of
connectivity after deletions and degree in arbitrary nonempty subgraphs.
-/
namespace KWZ
open SimpleGraph Filter Asymptotics
open scoped Classical
noncomputable section

theorem size_and_structure {ℓ : ℕ} (hl : 4 ≤ ℓ) :
    Fintype.card (Family.Vertex (ℓ-1)) = 7*ℓ+1 ∧
    (forbidden ℓ).edgeFinset.card = 12*ℓ ∧
    (∀ s : Set (Family.Vertex (ℓ-1)), s.ncard ≤ 1 → ((forbidden ℓ).induce sᶜ).Connected) ∧
    ∀ S : (forbidden ℓ).Subgraph, S.verts.Nonempty → ∃ v ∈ S.verts, S.degree v ≤ 2 := by
  haveI : NeZero (ℓ-1) := ⟨by omega⟩
  refine ⟨?_,?_,Family.connected_after (by omega),Family.degenerate⟩
  · rw [Family.card_vertex]
    omega
  · change (Family.H (ℓ-1)).edgeFinset.card = 12*ℓ
    rw [Family.card_edges]
    omega

theorem theorem_1_2 :
    ∃ ε : ℝ, 0 < ε ∧ ∀ ℓ : ℕ, Even ℓ → 58 ≤ ℓ →
    (forbidden ℓ).IsBipartite ∧ ¬ (forbidden ℓ).IsAcyclic ∧
    Fintype.card (Family.Vertex (ℓ-1)) = 7*ℓ+1 ∧
    (forbidden ℓ).edgeFinset.card = 12*ℓ ∧
    (∀ s : Set (Family.Vertex (ℓ-1)), s.ncard ≤ 1 → ((forbidden ℓ).induce sᶜ).Connected) ∧
    (∀ S : (forbidden ℓ).Subgraph, S.verts.Nonempty → ∃ v ∈ S.verts, S.degree v ≤ 2) ∧
    1 / Real.sqrt 2 ≤ liminf (fun n =>
      (extremalNumber n (forbidden ℓ):ℝ) / (n:ℝ)^((3:ℝ)/2)) atTop ∧
    liminf (fun n => (extremalNumber n (forbidden ℓ):ℝ) / (n:ℝ)^((3:ℝ)/2)) atTop ≤
        Real.sqrt 3 / 2 - ε ∧
    limsup (fun n => (extremalNumber n (forbidden ℓ):ℝ) / (n:ℝ)^((3:ℝ)/2)) atTop =
        Real.sqrt 3 / 2 ∧
    (∃ K : ℕ, ∀ k ≥ K, (extremalNumber (3^(2*k)) (forbidden ℓ):ℝ) / (3:ℝ)^(3*k) ≤
      Real.sqrt 3 / 2 - ε) ∧
    ∀ a : ℕ → ℕ, Tendsto a atTop atTop →
      (Tendsto (fun i => (extremalNumber (a i) (forbidden ℓ):ℝ)/(a i:ℝ)^((3:ℝ)/2))
        atTop (nhds (Real.sqrt 3/2)) ↔
      ∃ j : ℕ → ℕ, (∀ i, 0 < j i) ∧
        (fun i => (a i:ℝ)) ~[atTop] (fun i => (3:ℝ)^(2*j i-1))) := by
  obtain ⟨ε,hε,h⟩ := all_even_limits
  refine ⟨ε,hε,?_⟩
  intro ℓ he hl
  obtain ⟨ho,hm⟩ := length_params he hl
  obtain ⟨hb,hc,_⟩ := all_even_oscillation he hl
  obtain ⟨hv,he',hk,hd⟩ := size_and_structure (ℓ := ℓ) (by omega)
  obtain ⟨hs,hi,hg⟩ := h ℓ he hl
  exact ⟨hb,hc,hv,he',hk,hd,Two.lower_limit ho hm,hi,hs,hg,fun a => all_even_peak he hl⟩

end
end KWZ
