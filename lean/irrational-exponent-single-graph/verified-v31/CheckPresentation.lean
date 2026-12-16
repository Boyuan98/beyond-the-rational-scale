module
public import Reference

/- The initial reference put each proposition in the body of a definition.
Lean generated names for the proofs needed by the overloaded numerals.
The new reference puts the same proposition in a type. Re-elaborate the
initial spelling in a separate namespace and check by reflexivity that
none of the propositions changed. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace FirstPass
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

def GoalHosts : Prop := OrdinaryProblem

def GoalRatios : Prop :=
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
            atTop atTop))

def GoalMain : Prop :=
    ∃ K : ℕ, ∀ k : ℕ, K < k → k.Prime → k ≡ 1 [MOD 117] →
      let a := 2 - (k:ℝ) / (2 * (k:ℝ) - 117 - Real.sqrt 2 / (10^4 * (k:ℝ)))
      Irrational a ∧ 1 < a ∧ a < 3/2 ∧
      ∃ (m : ℕ) (F : SimpleGraph (Fin m)), F.Connected ∧ F.IsBipartite ∧
        (cycleGraph 4).Free F ∧ ¬ F.IsAcyclic ∧
        ∃ (c C : ℝ) (n₀ : ℕ), 0 < c ∧ 0 < C ∧ 1 ≤ n₀ ∧
          ∀ n : ℕ, n₀ ≤ n →
            c * (n:ℝ)^a ≤ (extremalNumber n F:ℝ) ∧
            (extremalNumber n F:ℝ) ≤ C * (n:ℝ)^a

def GoalOne : Prop :=
    ∃ (m : ℕ) (F : SimpleGraph (Fin m)) (a : ℝ),
      F.Connected ∧ F.IsBipartite ∧ (cycleGraph 4).Free F ∧ ¬ F.IsAcyclic ∧
      Irrational a ∧ 1 < a ∧ a < 3/2 ∧
      ∃ (c C : ℝ) (N : ℕ), 0 < c ∧ 0 < C ∧ ∀ n ≥ N,
        c * (n:ℝ)^a ≤ (extremalNumber n F:ℝ) ∧
        (extremalNumber n F:ℝ) ≤ C * (n:ℝ)^a

def GoalLimit : Prop :=
    ∃ (k m : ℕ) (F : SimpleGraph (Fin m)) (a : ℝ),
      10^40 < k ∧ k.Prime ∧ k ≡ 1 [MOD 117] ∧
      a = 2 - (k:ℝ) / (2 * (k:ℝ) - 117 - Real.sqrt 2 / (10^4 * (k:ℝ))) ∧
      Irrational a ∧ 1 < a ∧ a < 3/2 ∧ F.Connected ∧ F.IsBipartite ∧
      (cycleGraph 4).Free F ∧ ¬ F.IsAcyclic ∧
      (∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, (extremalNumber n F:ℝ) ≤ C * (n:ℝ)^a) ∧
      (∀ δ : ℝ, 0 < δ → ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop,
        c * (n:ℝ)^(a-δ) ≤ (extremalNumber n F:ℝ)) ∧
      Tendsto (fun n : ℕ => Real.log (extremalNumber n F:ℝ) / Real.log (n:ℝ))
        atTop (𝓝 a)

end Turaudit.Result

/- This last goal also tests the public abbreviations used in the family corollary.
They are written here under exactly the names expected in that corollary.
The comparator checks their bodies too. -/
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

namespace Result

def GoalFamily : Prop :=
  ∀ {b : ℝ} (_hb : b < 3/2) (A : ℕ),
    ∃ (k m : ℕ) (F : SimpleGraph (Fin m)),
      A < k ∧ Admissible k ∧ Shape F ∧ Irrational (alpha k) ∧
      b < alpha k ∧ 1 < alpha k ∧ alpha k < 3/2 ∧
      Lower (ex F) (alpha k) ∧ Upper (ex F) (alpha k) ∧
      Tendsto (rate (ex F)) atTop (𝓝 (alpha k))

end Result
end Turaudit
end FirstPass

namespace Presentation
def statement {P : Prop} (_ : P → P) : Prop := P

theorem unchangedMain :
    statement Turaudit.Result.GoalMain = FirstPass.Turaudit.Result.GoalMain := rfl
#print axioms unchangedMain

theorem unchangedOne :
    statement Turaudit.Result.GoalOne = FirstPass.Turaudit.Result.GoalOne := rfl
#print axioms unchangedOne

theorem unchangedHosts :
    statement Turaudit.Result.GoalHosts = FirstPass.Turaudit.Result.GoalHosts := rfl
#print axioms unchangedHosts

theorem unchangedLimit :
    statement Turaudit.Result.GoalLimit = FirstPass.Turaudit.Result.GoalLimit := rfl
#print axioms unchangedLimit

theorem unchangedFamily :
    statement Turaudit.Result.GoalFamily = FirstPass.Turaudit.Result.GoalFamily := rfl
#print axioms unchangedFamily

theorem unchangedRatios :
    statement Turaudit.Result.GoalRatios = FirstPass.Turaudit.Result.GoalRatios := rfl
#print axioms unchangedRatios

end Presentation
