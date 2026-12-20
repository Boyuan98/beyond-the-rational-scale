module

public import Audit.ToClean

/-! Padding preserves the cap. A copy with positive minimum degree lifts back to the original host. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Core
open SimpleGraph Finset Glue Filter Real
open scoped Classical
variable {W Z : Type*} [Fintype W] [Fintype Z] {J : SimpleGraph W}
    {m n k T : ℕ} {Q : SimpleGraph (Fin m)} {h : ℝ}

theorem degree_bound_map (f : W ↪ Z) {d : ℕ} (hd : ∀ x, J.degree x ≤ d) :
    ∀ y, (J.map f).degree y ≤ d := by
  intro y
  by_cases h : 0 < (J.map f).degree y
  · obtain ⟨z,hz⟩ := ((J.map f).degree_pos_iff_exists_adj y).mp h
    obtain ⟨x,_,_,rfl,_⟩ := (map_adj f J _ _).mp hz
    rw [degree_map_apply]
    exact hd x
  · omega

theorem edges_map (f : W ↪ Z) : edges (J.map f) = edges J := by
  unfold edges
  rw [← card_edgeFinset_map f J]
  congr 1
  ext e
  simp only [SimpleGraph.mem_edgeFinset]

omit [Fintype W] [Fintype Z] in
theorem unpad {v : ℕ} {G : SimpleGraph (Fin v)}
    (f : W ↪ Z) (hG : G ⊑ J.map f) (hh : 0<h) (hc : CleanHost Q k T n h G) :
    G ⊑ J := by
  have ha : ∀ x, ∃ y, G.Adj x y := by
    intro x
    apply (G.degree_pos_iff_exists_adj x).mp
    exact_mod_cast hh.trans_le (hc.2.2.2.2.1 x)
  by_contra hf
  exact free_map ha hf f hG

end Turaudit.Core
