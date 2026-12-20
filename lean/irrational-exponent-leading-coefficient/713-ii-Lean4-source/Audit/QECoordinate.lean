module

public import Audit.QEParametric

/-! Coordinate projections and their univariate zero tests. All finite-dimensional quantified tuples are handled by the same block theorem. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.QE
open Finset Polynomial
open scoped Classical
variable {I A R : Type} [CommRing R] {Q : Relation A I}

def output (Q : Relation A I) (i : I) (K : Type) [Field K] [IsAlgClosed K]
    (a : A → K) (z : K) := ∃ y : I → K, Q K a y ∧ y i=z

def coordinate (Q : Relation A I) (i : I) (a : A → R) (w : Env R[X]) :=
  output Q i w.K (w.φ ∘ Polynomial.C ∘ a) (w.φ X)

theorem over (Q : Relation A I) (i : I) (a : A → R) (w : Env R) (x : w.K) :
    coordinate Q i a (w.adjoin x) ↔ output Q i w.K (w.φ ∘ a) x := by
  have he : (w.adjoin x).φ ∘ Polynomial.C ∘ a=w.φ ∘ a := by
    funext j
    exact DFunLike.congr_fun (w.drop_map x) (a j)
  have ht : (w.adjoin x).φ X=x := by rw [Env.adjoin_eq,map_X,eval_X]
  unfold coordinate
  rw [he,ht]
  exact Iff.rfl

theorem Parametric.coordinate [Finite I] (h : Parametric Q) (i : I) (a : A → R) :
    Visible (QE.coordinate Q i a) := by
  let P : Family R[X] I := fun K _ _ f x => Q K (f ∘ Polynomial.C ∘ a) x ∧ x i=f X
  have hp : Definable P := by
    intro S _ g x
    apply ((h S (g ∘ Polynomial.C ∘ a) x).and (atom (x i-g X))).iff
    intro w
    change (_ ∧ w.φ (x i-g X)=0) ↔ (_ ∧ w.φ (x i)=w.φ (g X))
    rw [map_sub,sub_eq_zero]
    exact Iff.rfl
  exact hp.some

end Turaudit.QE
