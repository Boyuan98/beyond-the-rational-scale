module

public import Mathlib.Combinatorics.SimpleGraph.Extremal.Basic
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Data.Nat.ModEq
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.NumberTheory.Real.Irrational
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent

/-! Reference propositions for the stand-alone comparison. Only mathlib is imported.
The first is obtained by negating the text of part (ii) of
FormalConjectures/ErdosProblems/713.lean (The Formal Conjectures Authors, 2026,
Apache-2.0, blob 58409e507a9fc00d2ff4b2c4a22d8a7e97367bef).
The other three are restatements of our targets. Each proposition P appears as
the domain of the identity map P → P. Neither axioms nor conjectures are introduced. -/
@[expose] public section
set_option autoImplicit false
set_option linter.defProp false
noncomputable section
namespace AuditedGoals
open SimpleGraph Filter Topology
open scoped Classical

def FC (h :
    ¬ (∀ (q : ℕ) (G : SimpleGraph (Fin q)), G.IsBipartite → 2 ≤ G.edgeFinset.card →
      ∀ α c : ℝ, α ∈ Set.Ico 1 2 → 0 < c →
        Asymptotics.IsEquivalent atTop
          (fun n : ℕ => (extremalNumber n G : ℝ))
          (fun n : ℕ => c * (n : ℝ) ^ α) →
        α ∈ Set.range ((↑) : ℚ → ℝ))) := @h

def One (h :
    ∃ (m : ℕ) (F : SimpleGraph (Fin m)) (a : ℝ), F.Connected ∧ F.IsBipartite ∧
      (cycleGraph 4).Free F ∧ ¬ F.IsAcyclic ∧ Irrational a ∧ 4/3 < a ∧ a < 3/2 ∧
      0 < (a-1)^(a-1)/a^a ∧
      Tendsto (fun n : ℕ => (extremalNumber n F:ℝ)/(n:ℝ)^a)
        atTop (𝓝 ((a-1)^(a-1)/a^a))) := @h

def All (h :
    ∃ K : ℕ, ∀ k : ℕ, K < k → k.Prime → k ≡ 1 [MOD 117] →
      let a := 2 - (k:ℝ)/(2*(k:ℝ)-117-Real.sqrt 2/(10^4*(k:ℝ)))
      Irrational a ∧ 4/3 < a ∧ a < 3/2 ∧ 0 < (a-1)^(a-1)/a^a ∧
      ∃ (m : ℕ) (F : SimpleGraph (Fin m)), F.Connected ∧ F.IsBipartite ∧
        (cycleGraph 4).Free F ∧ ¬ F.IsAcyclic ∧
        Tendsto (fun n : ℕ => (extremalNumber n F:ℝ)/(n:ℝ)^a)
          atTop (𝓝 ((a-1)^(a-1)/a^a))) := @h

def Host (h :
    ∃ K : ℕ, ∀ k : ℕ, K < k → k.Prime → k ≡ 1 [MOD 117] →
      let a := 2 - (k:ℝ)/(2*(k:ℝ)-117-Real.sqrt 2/(10^4*(k:ℝ)))
      let c := (a-1)^(a-1)/a^a
      Irrational a ∧ 4/3 < a ∧ a < 3/2 ∧ 0<c ∧
      ∃ (m : ℕ) (F : SimpleGraph (Fin m)),
        F.Connected ∧ F.IsBipartite ∧ 2 ≤ F.edgeFinset.card ∧
        (¬ ∃ f : Fin 4 → Fin m, Function.Injective f ∧
          ∀ x y, (cycleGraph 4).Adj x y → F.Adj (f x) (f y)) ∧
        (∃ (v : Fin m) (p : F.Walk v v), p.IsCycle) ∧
        ∀ ε : ℝ, 0<ε → ∃ N : ℕ, 1≤N ∧ ∀ n : ℕ, N≤n →
          (∃ G : SimpleGraph (Fin n),
            (¬ ∃ f : Fin m → Fin n, Function.Injective f ∧
              ∀ x y, F.Adj x y → G.Adj (f x) (f y)) ∧
            (c-ε)*(n:ℝ)^a < (G.edgeFinset.card:ℝ)) ∧
          (∀ G : SimpleGraph (Fin n), (c+ε)*(n:ℝ)^a ≤ (G.edgeFinset.card:ℝ) →
            ∃ f : Fin m → Fin n, Function.Injective f ∧
              ∀ x y, F.Adj x y → G.Adj (f x) (f y))) := @h

end AuditedGoals
