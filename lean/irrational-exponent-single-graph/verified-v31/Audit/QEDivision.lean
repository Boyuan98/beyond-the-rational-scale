module

public import Audit.PolyFactor
public import Mathlib.Algebra.Polynomial.EraseLead

/-! A denominator-free division procedure over arbitrary coefficient rings. No regularity of the leading coefficient is needed until specialization. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.QE
open Finset Polynomial
open scoped Classical
variable {R : Type} [CommRing R] {f p q : R[X]}

def term (f p : R[X]) :=
  Polynomial.C p.leadingCoeff * X^(p.natDegree-f.natDegree)

def step (f p : R[X]) := Polynomial.C f.leadingCoeff * p - term f p * f

theorem step_le (h : f.natDegree≤p.natDegree) :
    (step f p).natDegree≤p.natDegree := by
  apply (natDegree_sub_le _ _).trans
  apply max_le
  · exact natDegree_mul_le.trans (by simp)
  apply natDegree_mul_le.trans
  have ht : (term f p).natDegree≤p.natDegree-f.natDegree :=
    natDegree_mul_le.trans (by rw [natDegree_C,zero_add];exact natDegree_X_pow_le _)
  omega

theorem killed (h : f.natDegree≤p.natDegree) :
    (step f p).coeff p.natDegree=0 := by
  rw [step,term,coeff_sub,coeff_C_mul,mul_right_comm (Polynomial.C _),
    coeff_mul_X_pow',ite_eq_left (Nat.sub_le _ _),Nat.sub_sub_self h,coeff_C_mul]
  exact sub_eq_zero.mpr (mul_comm _ _)

theorem drop (hf : 0<f.natDegree) (h : f.natDegree≤p.natDegree) :
    (step f p).natDegree<p.natDegree := by
  apply (step_le h).lt_of_ne
  intro he
  have hz : (step f p).leadingCoeff=0 := by rw [leadingCoeff,he,killed h]
  have := leadingCoeff_eq_zero.mp hz
  rw [this,natDegree_zero] at he
  omega

theorem divide (hf : 0<f.natDegree) (p : R[X]) :
    ∃ (r : R[X]) (i : ℕ) (a : R[X]), r.natDegree<f.natDegree ∧
      Polynomial.C f.leadingCoeff ^ i * p=r+a*f := by
  induction p using WellFounded.induction (measure (fun p : R[X] => p.natDegree)).wf with
  | h p ih =>
    by_cases hp : p.natDegree<f.natDegree
    · exact ⟨p,0,0,hp,by simp⟩
    obtain ⟨r,i,a,hr,ha⟩ := ih (step f p) (drop hf (le_of_not_gt hp))
    refine ⟨r,i+1,a+Polynomial.C f.leadingCoeff ^ i * term f p,hr,?_⟩
    rw [step] at ha
    rw [pow_succ]
    linear_combination ha

end Turaudit.QE
