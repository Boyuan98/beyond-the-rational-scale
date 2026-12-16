import Audit.IrrationalSharp

open SimpleGraph

#print SimpleGraph.extremalNumber
#print SimpleGraph.Free
#print SimpleGraph.IsContained
#print ChebyshevPsi
#check @StrongPNT
#print axioms StrongPNT
#check @Turaudit.Aux.ordinary
#print axioms Turaudit.Aux.ordinary
#check @Turaudit.Result.paper
#print axioms Turaudit.Result.paper
#check @Turaudit.Result.sharp
#print axioms Turaudit.Result.sharp
#check @Turaudit.Result.theorem_1_1
#print axioms Turaudit.Result.theorem_1_1
#check @Turaudit.Result.one_graph
#print axioms Turaudit.Result.one_graph

theorem independent_statement :
    ∃ K : ℕ, ∀ k : ℕ, K < k → Nat.Prime k → k % 117 = 1 →
      let α : ℝ := 2 - (k : ℝ) / (2 * (k : ℝ) - 117 - Real.sqrt 2 / (10^4 * (k : ℝ)))
      Irrational α ∧ 1 < α ∧ α < 3 / 2 ∧
      ∃ (m : ℕ) (F : SimpleGraph (Fin m)),
        F.Connected ∧ F.IsBipartite ∧ ¬ ((cycleGraph 4) ⊑ F) ∧ ¬ F.IsAcyclic ∧
        ∃ (c C : ℝ) (N : ℕ), 0 < c ∧ 0 < C ∧ 1 ≤ N ∧
          ∀ n : ℕ, N ≤ n →
            c * (n : ℝ)^α ≤ (SimpleGraph.extremalNumber n F : ℝ) ∧
            (SimpleGraph.extremalNumber n F : ℝ) ≤ C * (n : ℝ)^α :=
  Turaudit.Result.theorem_1_1

#print axioms independent_statement
