module

public import Audit.QEThin

/-! For each projection polynomial take one nonzero coefficient of its expansion in the first variable. Any fibre with more than D distinct first coordinates annihilates that coefficient. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.ThinGrid
open Finset MvPolynomial
open scoped Classical
variable {K I : Type} [Field K] {n d D : ℕ}

def Narrow (S : Finset (I → K)) (d D : ℕ) :=
  ∀ π : Fin d → I, ∃ p : MvPolynomial (Fin d) K, p≠0 ∧ p.totalDegree≤D ∧
    ∀ z∈S, eval (z ∘ π) p=0

theorem deep (p : MvPolynomial (Fin (d+1)) K) (hp : p≠0) (ht : p.totalDegree≤D) :
    ∃ q : MvPolynomial (Fin d) K, q≠0 ∧ q.totalDegree≤D ∧
      ∀ (s : Fin d → K) (T : Finset K), D<T.card →
        (∀ x∈T, eval (Fin.cons x s : Fin (d+1) → K) p=0) → eval s q=0 := by
  let P := MvPolynomial.finSuccEquiv K d p
  have hn : P≠0 := (map_ne_zero_iff _ (MvPolynomial.finSuccEquiv K d).injective).mpr hp
  have he : P.coeff P.natDegree≠0 := Polynomial.leadingCoeff_ne_zero.mpr hn
  have hm := (totalDegree_coeff_finSuccEquiv_add_le p P.natDegree he).trans ht
  refine ⟨_,he,(Nat.le_add_right _ _).trans hm,?_⟩
  intro s T hT hx
  have hh : (P.map (eval s)).natDegree < T.card :=
    (Polynomial.natDegree_map_le.trans ((Nat.le_add_left _ _).trans hm)).trans_lt hT
  have hz : P.map (eval s)=0 := by
    apply Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero' _ T _ hh
    intro x h
    exact (eval_eq_eval_mv_eval' s x p).symm.trans (hx x h)
  rw [←Polynomial.coeff_map,hz,Polynomial.coeff_zero]

theorem empty [Infinite K] {S : Finset (I → K)} (h : Narrow S 0 D) : S=∅ := by
  obtain ⟨p,hp,_,he⟩ := h Fin.elim0
  obtain ⟨x,hx⟩ := QE.anywhere p hp
  by_contra hn
  obtain ⟨z,hz⟩ := nonempty_iff_ne_empty.mpr hn
  exact hx (by rw [Subsingleton.elim x (z ∘ Fin.elim0)];exact he z hz)

end Turaudit.ThinGrid
