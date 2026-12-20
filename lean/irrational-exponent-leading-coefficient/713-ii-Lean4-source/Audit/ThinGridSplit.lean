module

public import Audit.ThinGridStep

/-! The smaller base and the base of large fibres inherit the required projection equations. Total cardinality is estimated by summing over distinct tails. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.ThinGrid
open Finset MvPolynomial
open scoped Classical
variable {K I : Type} [Field K] {n d D : ℕ}
variable {S : Finset (Fin (n+1) → K)} {E : Finset K}

def drop (z : Fin (n+1) → K) : Fin n → K := z ∘ Fin.succ

def rows (S : Finset (Fin (n+1) → K)) (w : Fin n → K) := S.filter fun z => drop z=w

def first (z : Fin (n+1) → K) := z 0

def heads (S : Finset (Fin (n+1) → K)) (w : Fin n → K) := (rows S w).image first

def wide (S : Finset (Fin (n+1) → K)) (D : ℕ) :=
  (S.image drop).filter fun w => D<(heads S w).card

omit [Field K] in
theorem card_heads (S : Finset (Fin (n+1) → K)) (w : Fin n → K) :
    (heads S w).card=(rows S w).card := by
  apply card_image_iff.mpr
  intro x hx y hy he
  have h := (mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm
  funext i
  cases i using Fin.cases
  · exact he
  exact congrFun h _

theorem small (h : Narrow S d D) : Narrow (S.image drop) d D := by
  intro π
  obtain ⟨p,hp,ht,he⟩ := h (Fin.succ ∘ π)
  refine ⟨p,hp,ht,?_⟩
  intro w hw
  obtain ⟨z,hz,rfl⟩ := mem_image.mp hw
  exact he z hz

theorem large (h : Narrow S (d+1) D) : Narrow (wide S D) d D := by
  intro π
  let u : Fin (d+1) → Fin (n+1) := Fin.cons 0 (Fin.succ ∘ π)
  obtain ⟨p,hp,ht,he⟩ := h u
  obtain ⟨q,hq,hr,hh⟩ := deep p hp ht
  refine ⟨q,hq,hr,?_⟩
  intro w hw
  apply hh _ _ (mem_filter.mp hw).2
  intro x hx
  obtain ⟨z,hz,rfl⟩ := mem_image.mp hx
  obtain ⟨hz,rfl⟩ := mem_filter.mp hz
  have hem : (Fin.cons (first z) (drop z ∘ π) : Fin (d+1) → K)=z ∘ u := by
    funext i
    cases i using Fin.cases <;> simp [drop,first,u]
  rw [hem]
  exact he z (mem_filter.mp hz).1

omit [Field K] in
theorem count (h : ∀ z∈S, ∀ i, z i∈E) (D : ℕ) :
    S.card≤D*(S.image drop).card + E.card*(wide S D).card := by
  have hh (w) : heads S w⊆E := by
    intro x hx
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hx
    exact h z (mem_filter.mp hz).1 0
  calc
    S.card = ∑ w∈S.image drop, (heads S w).card := by
      conv_lhs => rw [card_eq_sum_card_image drop]
      exact sum_congr rfl fun w _ => (card_heads S w).symm
    _ ≤ ∑ w∈S.image drop, (D+if D<(heads S w).card then E.card else 0) := by
      refine sum_le_sum fun w _ => ?_
      have hl := card_le_card (hh w)
      split <;> omega
    _ = _ := by rw [sum_add_distrib,←sum_filter];simp [wide,mul_comm]

end Turaudit.ThinGrid
