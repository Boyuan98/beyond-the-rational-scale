module

public import ReferenceNotation

/-! Six independent targets. No project module is imported.

For each goal P, we use the identity function (h : P) := h. This places P
in the TYPE of a declaration. In a term of the form “def goal : Prop := P”,
Lean extracts proofs for the numeral instances in P into auxiliary theorems.
The identity convention avoids that difference in the exported expressions.
Compare.lean requires BOTH the entire function type P → P and the value
(fun h : P => h) to match the actual theorem's type P exactly. This file
does not prove any of the six statements. -/
@[expose] public section
set_option autoImplicit false
-- We intentionally define six identity maps so both their type and value are exposed.
set_option linter.defProp false
noncomputable section
namespace Turaudit.Result
open SimpleGraph Filter Topology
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

def GoalHosts (h : OrdinaryProblem) := @h

def GoalRatios (h :
    ∃ K : ℕ, ∀ k : ℕ, K < k → k.Prime → k ≡ 1 [MOD 117] →
      let a : ℝ := 2 - (k:ℝ) / (2 * (k:ℝ) - 117 - Real.sqrt 2 / (10^4 * (k:ℝ)))
      Irrational a ∧ 1 < a ∧ a < 3/2 ∧
      ∃ (m : ℕ) (F : SimpleGraph (Fin m)), F.Connected ∧ F.IsBipartite ∧
        (cycleGraph 4).Free F ∧ ¬ F.IsAcyclic ∧
        (∃ (c C : ℝ) (N : ℕ), 0 < c ∧ 0 < C ∧ 1 ≤ N ∧ ∀ n ≥ N,
          c * (n:ℝ)^a ≤ (extremalNumber n F:ℝ) ∧
          (extremalNumber n F:ℝ) ≤ C * (n:ℝ)^a) ∧
        Tendsto (fun n : ℕ => Real.log (extremalNumber n F:ℝ) / Real.log (n:ℝ))
          atTop (𝓝 a) ∧
        (∀ b : ℝ, a < b →
          Tendsto (fun n : ℕ => (extremalNumber n F:ℝ) / (n:ℝ)^b) atTop (𝓝 0)) ∧
        (∀ b : ℝ, b < a →
          Tendsto (fun n : ℕ => (extremalNumber n F:ℝ) / (n:ℝ)^b) atTop atTop) ∧
        (∀ q : ℚ,
          (a < (q:ℝ) ∧ Tendsto (fun n : ℕ => (extremalNumber n F:ℝ) / (n:ℝ)^(q:ℝ))
            atTop (𝓝 0)) ∨
          ((q:ℝ) < a ∧ Tendsto (fun n : ℕ => (extremalNumber n F:ℝ) / (n:ℝ)^(q:ℝ))
            atTop atTop))) := @h

def GoalMain (h :
    ∃ K : ℕ, ∀ k : ℕ, K < k → k.Prime → k ≡ 1 [MOD 117] →
      let a := 2 - (k:ℝ) / (2 * (k:ℝ) - 117 - Real.sqrt 2 / (10^4 * (k:ℝ)))
      Irrational a ∧ 1 < a ∧ a < 3/2 ∧
      ∃ (m : ℕ) (F : SimpleGraph (Fin m)), F.Connected ∧ F.IsBipartite ∧
        (cycleGraph 4).Free F ∧ ¬ F.IsAcyclic ∧
        ∃ (c C : ℝ) (n₀ : ℕ), 0 < c ∧ 0 < C ∧ 1 ≤ n₀ ∧
          ∀ n : ℕ, n₀ ≤ n →
            c * (n:ℝ)^a ≤ (extremalNumber n F:ℝ) ∧
            (extremalNumber n F:ℝ) ≤ C * (n:ℝ)^a) := @h

def GoalOne (h :
    ∃ (m : ℕ) (F : SimpleGraph (Fin m)) (a : ℝ),
      F.Connected ∧ F.IsBipartite ∧ (cycleGraph 4).Free F ∧ ¬ F.IsAcyclic ∧
      Irrational a ∧ 1 < a ∧ a < 3/2 ∧
      ∃ (c C : ℝ) (N : ℕ), 0 < c ∧ 0 < C ∧ ∀ n ≥ N,
        c * (n:ℝ)^a ≤ (extremalNumber n F:ℝ) ∧
        (extremalNumber n F:ℝ) ≤ C * (n:ℝ)^a) := @h

def GoalLimit (h :
    ∃ (k m : ℕ) (F : SimpleGraph (Fin m)) (a : ℝ),
      10^40 < k ∧ k.Prime ∧ k ≡ 1 [MOD 117] ∧
      a = 2 - (k:ℝ) / (2 * (k:ℝ) - 117 - Real.sqrt 2 / (10^4 * (k:ℝ))) ∧
      Irrational a ∧ 1 < a ∧ a < 3/2 ∧ F.Connected ∧ F.IsBipartite ∧
      (cycleGraph 4).Free F ∧ ¬ F.IsAcyclic ∧
      (∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, (extremalNumber n F:ℝ) ≤ C * (n:ℝ)^a) ∧
      (∀ δ : ℝ, 0 < δ → ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop,
        c * (n:ℝ)^(a-δ) ≤ (extremalNumber n F:ℝ)) ∧
      Tendsto (fun n : ℕ => Real.log (extremalNumber n F:ℝ) / Real.log (n:ℝ))
        atTop (𝓝 a)) := @h

end Turaudit.Result

namespace Turaudit
open Filter SimpleGraph Topology

namespace Result

def GoalFamily (h :
  ∀ {b : ℝ} (_hb : b < 3/2) (A : ℕ),
    ∃ (k m : ℕ) (F : SimpleGraph (Fin m)),
      A < k ∧ Admissible k ∧ Shape F ∧ Irrational (alpha k) ∧
      b < alpha k ∧ 1 < alpha k ∧ alpha k < 3/2 ∧
      Lower (ex F) (alpha k) ∧ Upper (ex F) (alpha k) ∧
      Tendsto (rate (ex F)) atTop (𝓝 (alpha k))) := @h

end Result
end Turaudit
