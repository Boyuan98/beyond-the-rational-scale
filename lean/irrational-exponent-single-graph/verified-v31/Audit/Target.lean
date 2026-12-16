module

public import Audit.Arithmetic
public import Mathlib.Combinatorics.SimpleGraph.Extremal.Basic
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! Ordinary, non-induced Turán numbers. The goal propositions below are definitions.
The single graph is outside all limits and both sides use the same graph. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit
open Filter SimpleGraph

def Shape {V : Type*} (F : SimpleGraph V) : Prop :=
  F.Connected ∧ F.IsBipartite ∧ (cycleGraph 4).Free F ∧ ¬ F.IsAcyclic

def ex {V : Type*} (F : SimpleGraph V) (n : ℕ) : ℝ := (extremalNumber n F : ℝ)

def Lower (f : ℕ → ℝ) (a : ℝ) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop, c * (n : ℝ)^a ≤ f n

def Upper (f : ℕ → ℝ) (a : ℝ) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop, f n ≤ c * (n : ℝ)^a

def WeakRate (f : ℕ → ℝ) (a : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
    (n : ℝ)^(a-ε) ≤ f n ∧ f n ≤ (n : ℝ)^(a+ε)

def SharpAt (k : ℕ) : Prop :=
  ∃ m : ℕ, ∃ F : SimpleGraph (Fin m), Shape F ∧
    Lower (ex F) (alpha k) ∧ Upper (ex F) (alpha k)

def WeakAt (k : ℕ) : Prop :=
  ∃ m : ℕ, ∃ F : SimpleGraph (Fin m), Shape F ∧ WeakRate (ex F) (alpha k)

def Admissible (k : ℕ) : Prop := 10^40 < k ∧ k.Prime ∧ k ≡ 1 [MOD 117]
def OneWeak : Prop := ∃ k : ℕ, Admissible k ∧ WeakAt k
def OneSharp : Prop := ∃ k : ℕ, Admissible k ∧ SharpAt k
def PaperGoal : Prop :=
  ∃ K : ℕ, ∀ k : ℕ, K < k → k.Prime → k ≡ 1 [MOD 117] → SharpAt k

theorem one_sharp_of_paper (h : PaperGoal) : OneSharp := by
  obtain ⟨K,hK⟩ := h
  obtain ⟨k,hp,hk,hr⟩ := choose_k (max K (10^40))
  exact ⟨k,⟨(le_max_right _ _).trans_lt hk,hp,hr⟩,
    hK k ((le_max_left _ _).trans_lt hk) hp hr⟩

theorem Shape.no_isolates {V : Type*} {F : SimpleGraph V} (hF : Shape F) :
    ∀ v, ∃ w, F.Adj v w := by
  rcases subsingleton_or_nontrivial V with h|h
  · exact False.elim (hF.2.2.2 IsAcyclic.of_subsingleton)
  exact hF.1.preconnected.exists_adj_of_nontrivial

/-- A copy of a graph without isolated vertices cannot use a padding vertex. -/
theorem free_map {V W U : Type*} {G : SimpleGraph V} {F : SimpleGraph W}
    (hn : ∀ x, ∃ y, F.Adj x y) (h : F.Free G) (f : V ↪ U) : F.Free (G.map f) := by
  rintro ⟨g⟩
  have ht : ∀ x, ∃ v, f v = g.toHom x := by
    intro x
    obtain ⟨y,hxy⟩ := hn x
    obtain ⟨u,_,_,he,_⟩ := (map_adj f G _ _).mp (g.toHom.map_adj hxy)
    exact ⟨u,he⟩
  choose t ht' using ht
  have hi : Function.Injective t := by
    intro x y hxy
    apply g.injective
    rw [← ht', ← ht', hxy]
  have ha : ∀ {x y}, F.Adj x y → G.Adj (t x) (t y) := by
    intro x y hxy
    rw [← map_adj_apply (f := f), ht', ht']
    exact g.toHom.map_adj hxy
  exact h ⟨⟨⟨t,ha⟩,hi⟩⟩

open scoped Classical in
theorem pad_bound {m n : ℕ} {W : Type*} {G : SimpleGraph (Fin m)} {F : SimpleGraph W}
    (hF : Shape F) (h : F.Free G) (hm : m ≤ n) :
    (G.edgeFinset.card : ℝ) ≤ ex F n := by
  let f : Fin m ↪ Fin n := Fin.castLEEmb hm
  have hh := card_edgeFinset_le_extremalNumber (free_map hF.no_isolates h f)
  rw [Fintype.card_fin] at hh
  have hh' : G.edgeFinset.card ≤ extremalNumber n F := by
    rw [← card_edgeFinset_map f G]
    convert hh using 2
    ext e
    simp only [SimpleGraph.mem_edgeFinset]
  unfold ex
  exact_mod_cast hh'

end Turaudit
