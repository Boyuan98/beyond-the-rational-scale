module

public import Mathlib.Data.Finset.Union
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.Linarith

/-! Finite batches of conditions on an arbitrary space of assignments.
A batch may have its own assignment. No globally coherent embedding is assumed. -/
@[expose] public section
set_option autoImplicit false
namespace Turaudit.Local
open Finset

variable {Ω ι : Type*}

def Holds (ω : Ω) (T : Finset (Ω → Prop)) := ∀ P ∈ T, P ω

def Cons (base : Set (Ω → Prop)) (b : ℕ) :=
  ∀ T : Finset (Ω → Prop), (↑T ⊆ base) → T.card ≤ b → ∃ ω, Holds ω T

def Witness (base : Set (Ω → Prop)) (u : ℕ) (P : Ω → Prop) :=
  ∃ T : Finset (Ω → Prop), (↑T ⊆ base) ∧ T.card ≤ u ∧ ∀ ω, Holds ω T → P ω

theorem lower {base : Set (Ω → Prop)} {a b : ℕ} (hs : Cons base b) (hab : a ≤ b) :
    Cons base a := fun T hT hc => hs T hT (hc.trans hab)

theorem old {base : Set (Ω → Prop)} {P : Ω → Prop} (h : P ∈ base) {u : ℕ}
    (hu : 0 < u) : Witness base u P := by
  refine ⟨{P},by simpa using h, by rw [card_singleton]; exact hu,?_⟩
  exact fun ω hw => hw P (mem_singleton_self _)

open scoped Classical in
theorem join_witnesses {base : Set (Ω → Prop)} {u : ℕ} (I : Finset ι)
    (P : ι → Ω → Prop) (hw : ∀ i ∈ I, Witness base u (P i)) :
    Witness base (I.card * u) (fun ω => ∀ i ∈ I, P i ω) := by
  classical
  have hh : ∀ i : ι, ∃ T : Finset (Ω → Prop), ↑T ⊆ base ∧ T.card ≤ u ∧
      (i ∈ I → ∀ ω, Holds ω T → P i ω) := by
    intro i
    by_cases hi : i ∈ I
    · obtain ⟨T,h₁,h₂,h₃⟩ := hw i hi
      exact ⟨T,h₁,h₂,fun _ => h₃⟩
    · exact ⟨∅,by simp,by simp,fun h => False.elim (hi h)⟩
  choose T h₁ h₂ h₃ using hh
  refine ⟨I.biUnion T,?_,?_,?_⟩
  · intro q hq
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp hq
    exact h₁ i hi
  · apply le_trans card_biUnion_le
    simpa using (Finset.sum_le_sum (s := I) (f := fun i => (T i).card)
      (g := fun _ => u) (fun i _ => h₂ i))
  · intro ω hω i hi
    exact h₃ i hi ω (fun q hq => hω q (mem_biUnion.mpr ⟨i,hi,hq⟩))

theorem adjoin_family {base Γ : Set (Ω → Prop)} {u b : ℕ}
    (hw : ∀ P ∈ Γ, Witness base u P) (hc : Cons base (max 1 u * b)) :
    Cons (base ∪ Γ) b := by
  intro T hT ht
  have h : ∀ P ∈ T, Witness base (max 1 u) P := by
    intro P hp
    rcases hT hp with hσ|hγ
    · exact old hσ (le_max_left 1 u)
    · obtain ⟨S,h1,h2,h3⟩ := hw P hγ
      exact ⟨S,h1,h2.trans (le_max_right 1 u),h3⟩
  obtain ⟨S,hS,hcS,hs⟩ := join_witnesses T id h
  have hbound : S.card ≤ max 1 u * b :=
    hcS.trans (by rw [mul_comm]; exact Nat.mul_le_mul_left _ ht)
  obtain ⟨ω,hω⟩ := hc S hS hbound
  exact ⟨ω,hs ω hω⟩

theorem failed_branch {base : Set (Ω → Prop)} {b : ℕ} {P : Ω → Prop}
    (h : ¬ Cons (insert P base) b) : Witness base b (fun ω => ¬ P ω) := by
  classical
  unfold Cons at h
  push Not at h
  obtain ⟨T,hT,hc,ht⟩ := h
  refine ⟨T.erase P,?_,card_erase_le.trans hc,?_⟩
  · intro q hq
    obtain ⟨hne,hmem⟩ := mem_erase.mp hq
    exact (Set.mem_insert_iff.mp (hT hmem)).resolve_left hne
  · intro ω hω hp
    apply ht ω
    intro q hq
    by_cases e : q = P
    · exact e.symm ▸ hp
    exact hω q (mem_erase.mpr ⟨e,hq⟩)

theorem choose_branch [Fintype ι] {base : Set (Ω → Prop)} {b u : ℕ}
    (P : ι → Ω → Prop) (hw : Witness base u (fun ω => ∃ i, P i ω))
    (hc : Cons base (u + Fintype.card ι * b)) :
    ∃ i, Cons (insert (P i) base) b := by
  classical
  by_contra! h
  obtain ⟨T,hT,ht,h₁⟩ := hw
  obtain ⟨S,hS,hs,h₂⟩ := join_witnesses univ (fun i ω => ¬ P i ω)
    (fun i _ => failed_branch (h i))
  rw [card_univ] at hs
  obtain ⟨ω,hω⟩ := hc (T ∪ S) (by simpa using Set.union_subset hT hS)
    ((card_union_le _ _).trans (Nat.add_le_add ht hs))
  obtain ⟨i,hi⟩ := h₁ ω (fun q hq => hω q (mem_union_left S hq))
  exact h₂ ω (fun q hq => hω q (mem_union_right T hq)) i (mem_univ _) hi

/-- A single orientation works for all small batches if each doubled batch
works in at least one orientation. The realization may still vary. -/
theorem orient {P : Set (Ω → Prop)} {b : ℕ} (left right : Ω → Prop)
    (h : ∀ T : Finset (Ω → Prop), (↑T ⊆ P) → T.card ≤ 2*b →
        ∃ ω, Holds ω T ∧ (left ω ∨ right ω)) :
    (∀ T : Finset (Ω → Prop), (↑T ⊆ P) → T.card ≤ b →
        ∃ ω, Holds ω T ∧ left ω) ∨
    (∀ T : Finset (Ω → Prop), (↑T ⊆ P) → T.card ≤ b →
        ∃ ω, Holds ω T ∧ right ω) := by
  classical
  by_contra! he
  obtain ⟨⟨S,hS,hs,hL⟩,⟨T,hT,ht,hR⟩⟩ := he
  obtain ⟨ω,hω,h'⟩ := h (S ∪ T) (by simpa using Set.union_subset hS hT)
    ((card_union_le _ _).trans (by omega))
  rcases h' with h'|h'
  · exact hL ω (fun q hq => hω q (mem_union_left T hq)) h'
  · exact hR ω (fun q hq => hω q (mem_union_right S hq)) h'

end Turaudit.Local
