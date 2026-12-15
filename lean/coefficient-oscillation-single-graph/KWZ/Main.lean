import KWZ.Lower
import KWZ.Asymptotic

/-!
# An intermediate reduction to the graph obstruction
The field lower bound and monotonicity do not use an obstruction hypothesis.
The reduction takes its exclusion as an explicit argument. KWZ.Threshold
later proves this exclusion and the unconditional main result.
-/
namespace KWZ.Fixed
open SimpleGraph Finset

def NearAt (i k : ℕ) : Prop :=
  ∃ G : SimpleGraph (Fin (trough k)), ∃ _ : DecidableRel G.Adj, H.Free G ∧
    3 * (i+1) * (trough k)^3 <
      4 * (i+1) * (#G.edgeFinset)^2 + (trough k)^3

def GraphObstruction : Prop := ∃ u : ℕ → ℕ, StrictMono u ∧ ∀ i, NearAt i (u i)

theorem H_ne_bot : H ≠ ⊥ := by
  intro he
  exact has_cycle (he.symm ▸ isAcyclic_bot)

theorem obstruction_iff : Obstruction ex ↔ GraphObstruction := by
  constructor
  · rintro ⟨u,hu,h⟩
    refine ⟨u,hu,fun i => ?_⟩
    obtain ⟨G,inst,hg⟩ := exists_isExtremal_free (V := Fin (trough (u i))) H_ne_bot
    refine ⟨G,inst,hg.prop,?_⟩
    rw [card_edgeFinset_of_isExtremal_free hg, Fintype.card_fin]
    exact h i
  · rintro ⟨u,hu,h⟩
    refine ⟨u,hu,fun i => ?_⟩
    obtain ⟨G,inst,hg,hbound⟩ := h i
    have he := card_edgeFinset_le_extremalNumber hg
    rw [Fintype.card_fin] at he
    apply lt_of_lt_of_le hbound
    exact Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left he 2)) _

theorem gap_iff : Gap ex ↔ ¬ GraphObstruction :=
  (gap_iff_no_obstruction ex).trans (not_congr obstruction_iff)

theorem conditional_natural (no : ¬ GraphObstruction) : Scale ex ∧ Separated ex :=
  arithmetic_interface ex_mono peak_bound (mt obstruction_iff.mp no)

theorem conditional_fixed (no : ¬ GraphObstruction) :
    H.IsBipartite ∧ ¬ H.IsAcyclic ∧ Goal32 (fun n => extremalNumber n H) :=
  ⟨bipartite, has_cycle, asymptotic_interface ex_mono peak_bound (mt obstruction_iff.mp no)⟩

theorem conditional_exists (no : ¬ GraphObstruction) :
    ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V),
      G.IsBipartite ∧ ¬ G.IsAcyclic ∧ Goal32 (fun n => extremalNumber n G) :=
  ⟨Vertex, inferInstance, H, conditional_fixed no⟩

end KWZ.Fixed
