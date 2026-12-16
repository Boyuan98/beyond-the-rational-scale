module

public import Audit.QEOne

/-! Uniform quantification over a finite block of variables. The parameter ring is arbitrary and can be enlarged by one indeterminate at each induction step. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.QE
open Finset Polynomial
open scoped Classical
variable {R S : Type} [CommRing R] [CommRing S] {I : Type}

abbrev Family (R : Type) [CommRing R] (I : Type) :=
  ∀ (K : Type) [Field K] [IsAlgClosed K], (R →+* K) → (I → K) → Prop

def partialEval (P : Family R I) (J : Finset I) (ι : R →+* S) (a : I → S)
    (w : Env S) := ∃ y : I → w.K,
  (∀ i∉J, y i=w.φ (a i)) ∧ P w.K (w.φ.comp ι) y

def slot [DecidableEq I] (a : I → S) (i j : I) : S[X] :=
  if j=i then X else Polynomial.C (a j)

theorem Env.compose (w : Env S) (x : w.K) (ι : R →+* S) :
    ((w.adjoin x).φ.comp (Polynomial.C.comp ι) : R →+* w.K)=w.φ.comp ι := by
  ext z
  change (Polynomial.map w.φ (Polynomial.C (ι z))).eval x=w.φ (ι z)
  rw [map_C,eval_C]

theorem read_slot (w : Env S) (x : w.K) (a : I → S) (i j : I) :
    (w.adjoin x).φ (slot a i j)=(if j=i then x else w.φ (a j)) := by
  rw [Env.adjoin_eq,slot]
  split <;> simp <;> rfl

theorem step_iff (P : Family R I) (J : Finset I) (i : I)
    (ι : R →+* S) (a : I → S) (w : Env S) :
    (∃ x, partialEval P J (Polynomial.C.comp ι) (slot a i) (w.adjoin x)) ↔
      partialEval P (insert i J) ι a w := by
  constructor
  · rintro ⟨x,y,hy,hp⟩
    refine ⟨y,?_,?_⟩
    · intro j hj
      rw [mem_insert,not_or] at hj
      exact (hy j hj.2).trans ((read_slot w x a i j).trans (ite_eq_right hj.1))
    change P w.K ((w.adjoin x).φ.comp (Polynomial.C.comp ι)) y at hp
    rw [w.compose] at hp
    exact hp
  rintro ⟨y,hy,hp⟩
  refine ⟨y i,y,?_,?_⟩
  · intro j hj
    apply Eq.trans _ (read_slot w (y i) a i j).symm
    by_cases he : j=i
    · rw [ite_eq_left he,he]
    rw [ite_eq_right he]
    exact hy j (by simp [he,hj])
  change P w.K ((w.adjoin (y i)).φ.comp (Polynomial.C.comp ι)) y
  rw [w.compose]
  exact hp

end Turaudit.QE
