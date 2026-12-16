module

public import Audit.ChooseThree

/-! Three-edge walks and unique completions in the threshold-two case. Both directions of the bipartition are initially counted. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Boards
open SimpleGraph Finset Pairing Low FinCount
open scoped Classical
variable {W : Type*} [Fintype W] {G : SimpleGraph W} {D d q : ℕ}

def light (G : SimpleGraph W) (x y : W) := ¬ broad G 2 x y

theorem light.ne {x y : W} (h : light G x y) : x≠y := fun e => h (Or.inl e)

theorem light.symm {x y : W} (h : light G x y) : light G y x := by
  have he : cn G y x = cn G x y := by ext; simp only [cn_mem,and_comm]
  intro hb
  apply h
  rcases hb with heq|hc
  · exact Or.inl heq.symm
  · right
    rwa [← cn_count,he,cn_count] at hc

theorem light.unique {x y a b : W} (h : light G x y)
    (h₁ : G.Adj x a) (h₂ : G.Adj y a) (h₃ : G.Adj x b) (h₄ : G.Adj y b) : a=b := by
  have he : (cn G x y).card ≤ 1 := by
    rw [cn_count]
    exact Nat.le_of_not_lt fun hh => h (Or.inr hh)
  exact card_le_one.mp he _ ((cn_mem G).mpr ⟨h₁,h₂⟩) _ ((cn_mem G).mpr ⟨h₃,h₄⟩)

abbrev Walk (W : Type*) := W × W × W × W

def walks (G : SimpleGraph W) := choices (univ : Finset W) fun v =>
  choices (G.neighborFinset v) fun A => choices (G.neighborFinset A) fun a => G.neighborFinset a

theorem walk_mem {v A a j : W} :
    (v,A,a,j) ∈ walks G ↔ G.Adj v A ∧ G.Adj A a ∧ G.Adj a j := by
  simp only [walks,mem_choices,mem_univ,true_and,mem_neighborFinset]

theorem walk_count (hd : ∀ x, d ≤ G.degree x) :
    2*G.edgeFinset.card*(d*d) ≤ (walks G).card := by
  rw [← G.sum_degrees_eq_twice_card_edges,sum_mul,walks,card_choices]
  refine sum_le_sum fun x _ => choices_ge _ _ (G.card_neighborFinset_eq_degree x).ge ?_
  intro A _
  exact choices_ge _ _ (by rw [G.card_neighborFinset_eq_degree]; exact hd A)
    (fun a _ => by rw [G.card_neighborFinset_eq_degree]; exact hd a)

end Turaudit.Boards
