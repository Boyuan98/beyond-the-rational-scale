module

public import Mathlib.Combinatorics.SimpleGraph.Extremal.Basic
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Data.Nat.ModEq
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.NumberTheory.Real.Irrational
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/- This file fixes the abbreviations in the formulation of the family result.
It depends only on mathlib. Their bodies are also compared by Compare.lean. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit
open Filter SimpleGraph Topology

def C (k : ℕ) := 10000 * k
def xi (k : ℕ) : ℝ := Real.sqrt 2 / (C k : ℝ)
def den (k : ℕ) (w : ℝ) := 2 * (k : ℝ) - 117 - w
def exponent (k : ℕ) (w : ℝ) := 2 - (k : ℝ) / den k w
def alpha (k : ℕ) := exponent k (xi k)

def Shape {V : Type*} (F : SimpleGraph V) : Prop :=
  F.Connected ∧ F.IsBipartite ∧ (cycleGraph 4).Free F ∧ ¬ F.IsAcyclic

def ex {V : Type*} (F : SimpleGraph V) (n : ℕ) : ℝ := (extremalNumber n F : ℝ)

def Lower (f : ℕ → ℝ) (a : ℝ) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop, c * (n : ℝ)^a ≤ f n

def Upper (f : ℕ → ℝ) (a : ℝ) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop, f n ≤ c * (n : ℝ)^a

def Admissible (k : ℕ) : Prop := 10^40 < k ∧ k.Prime ∧ k ≡ 1 [MOD 117]
def rate (f : ℕ → ℝ) (n : ℕ) := Real.log (f n) / Real.log (n : ℝ)

end Turaudit
