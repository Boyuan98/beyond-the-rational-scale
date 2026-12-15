import KWZ.Accuracy

/-!
# A uniform gap at even powers
No combinatorial or analytic input beyond the previous modules is required.
-/
namespace KWZ.Extract
open SimpleGraph Finset Uniform Stability Codegree Trim Fixed
open scoped Classical
noncomputable section
variable {X : Type} [Fintype X] {G : SimpleGraph X} {ε : ℝ}

theorem eventually_big (hp : 0 < ε) (hs : ε ≤ 1) :
    ∃ N : ℕ, ∀ n ≥ N, Big (Trim.root n) ε := by
  let L : ℝ := max 100000 (1000000000 * Trim.constant / ε)
  obtain ⟨N,hN⟩ := exists_nat_gt (L^4000)
  refine ⟨N,fun n hn => ?_⟩
  have h : L ≤ Trim.root n := by
    by_contra! hh
    have ht := pow_le_pow_left₀ (root_nonneg n) hh.le 4000
    rw [← root_order] at ht
    exact (not_lt_of_ge ((Nat.cast_le.mpr hn).trans ht)) hN
  obtain ⟨h₁,h₂⟩ := max_le_iff.mp h
  exact ⟨hp,hs,h₁,by rw [mul_comm ε];exact (div_le_iff₀ hp).mp h₂⟩

def tol : ℝ := 1 / 10^200
lemma tol_pos : 0 < tol := by unfold tol; positivity
lemma tol_small : tol ≤ 1 := by norm_num [tol]

theorem even_graph {k : ℕ} (ho : Fintype.card X = trough k)
    (hn : 2*denom ≤ Fintype.card X) (hb : Big (Trim.root (Fintype.card X)) tol)
    (hg : H.Free G) :
    arcs G ^2 + tol/2 * (size X)^3 < 3 * (size X)^3 := by
  by_contra! hl
  haveI : Nonempty X := Fintype.card_pos_iff.mp (lt_of_lt_of_le (by norm_num [denom]) hn)
  obtain ⟨F,_,hf⟩ := hb.extract (root_order _) hg hl
  exact not_prepared ho hn (hf.prepared (by norm_num [tol]))

end
end KWZ.Extract

namespace KWZ.Fixed
open SimpleGraph Finset Uniform Stability Codegree Trim Extract
noncomputable section

/-- This explicit denominator is deliberately very loose. -/
abbrev gapDenom : ℕ := 2 * 10^200

theorem gap_numeric :
    ∃ K, ∀ k ≥ K, 4 * gapDenom * ex (trough k)^2 + (trough k)^3 ≤
      3 * gapDenom * (trough k)^3 := by
  obtain ⟨N,hN⟩ := eventually_big tol_pos tol_small
  refine ⟨max N (2*denom),fun k hk => ?_⟩
  have hx := hk.trans (trough_strict.id_le k)
  obtain ⟨hn,hb⟩ := max_le_iff.mp hx
  obtain ⟨G,inst,hg⟩ := exists_isExtremal_free (V := Fin (trough k)) H_ne_bot
  have hr := even_graph (Fintype.card_fin (trough k))
    (by rw [Fintype.card_fin];exact hb) (by rw [Fintype.card_fin];exact hN _ hn) hg.prop
  rw [arcs_edges,card_edgeFinset_of_isExtremal_free hg,size,Fintype.card_fin] at hr
  change (2*(ex (trough k):ℝ))^2 + tol/2 * (trough k:ℝ)^3 < 3 * (trough k:ℝ)^3 at hr
  have hh : 4*(gapDenom:ℝ)*(ex (trough k):ℝ)^2 + (trough k:ℝ)^3 ≤
      3*(gapDenom:ℝ)*(trough k:ℝ)^3 := by
    norm_num only [gapDenom,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
    unfold tol at hr
    linarith only [hr]
  exact_mod_cast hh

theorem gap : Gap ex := ⟨gapDenom,by unfold gapDenom; positivity,gap_numeric⟩

theorem no_obstruction : ¬ GraphObstruction := gap_iff.mp gap

theorem natural_oscillation : Scale ex ∧ Separated ex :=
  ⟨scale_of_gap ex_mono peak_bound gap,separated_of_gap peak_bound gap⟩

/-- The fixed witness is an ordinary finite simple graph with a cycle. -/
theorem oscillation :
    H.IsBipartite ∧ ¬ H.IsAcyclic ∧ Goal32 (fun n => extremalNumber n H) :=
  conditional_fixed no_obstruction

end
end KWZ.Fixed

namespace KWZ
open Filter Asymptotics SimpleGraph

/-- A fixed bipartite graph with a cycle whose ordinary Turán number
has order n^(3/2) and no asymptotic leading coefficient. -/
theorem exists_bipartite_oscillation :
    ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V),
      G.IsBipartite ∧ ¬ G.IsAcyclic ∧
      ((fun n => (extremalNumber n G:ℝ)) =Θ[atTop] (fun n => (n:ℝ)^((3:ℝ)/2))) ∧
      ¬ ∃ a : ℝ, Tendsto (fun n => (extremalNumber n G:ℝ) / (n:ℝ)^((3:ℝ)/2)) atTop (nhds a) :=
  Fixed.conditional_exists Fixed.no_obstruction

end KWZ
