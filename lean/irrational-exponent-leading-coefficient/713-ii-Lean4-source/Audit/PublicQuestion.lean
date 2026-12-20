module

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.NumberTheory.Real.Irrational
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! A stand-alone formulation of Theorem 1.1 using arbitrary hosts and explicitly injective edge-preserving maps. No project module is imported. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Result
open SimpleGraph
open scoped Classical
def OrdinaryProblem : Prop :=
  ∃ K : ℕ, ∀ k : ℕ, K < k → Nat.Prime k → k % 117 = 1 →
    let a : ℝ := 2 - (k : ℝ) / (2 * (k : ℝ) - 117 - Real.sqrt 2 / (10^4 * (k : ℝ)))
    Irrational a ∧ 1 < a ∧ a < 3/2 ∧
    ∃ (m : ℕ) (F : SimpleGraph (Fin m)),
      F.Connected ∧ F.IsBipartite ∧
      (¬ ∃ f : Fin 4 → Fin m, Function.Injective f ∧
          ∀ x y, (cycleGraph 4).Adj x y → F.Adj (f x) (f y)) ∧
      (∃ (v : Fin m) (p : F.Walk v v), p.IsCycle) ∧
      ∃ (c C : ℝ) (N : ℕ), 0 < c ∧ 0 < C ∧ 1 ≤ N ∧
        ∀ (n : ℕ), N ≤ n →
          (∃ G : SimpleGraph (Fin n),
            (¬ ∃ f : Fin m → Fin n, Function.Injective f ∧
              ∀ x y, F.Adj x y → G.Adj (f x) (f y)) ∧
            c * (n:ℝ)^a ≤ (G.edgeFinset.card:ℝ)) ∧
          (∀ G : SimpleGraph (Fin n), C * (n:ℝ)^a < (G.edgeFinset.card:ℝ) →
            ∃ f : Fin m → Fin n, Function.Injective f ∧
              ∀ x y, F.Adj x y → G.Adj (f x) (f y))

end Turaudit.Result
