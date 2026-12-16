module

public import Audit.QEThin

/-! The restriction of a multivariate polynomial to an affine line has univariate degree bounded by its total degree, also in small characteristic. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Perturb
open Finset Polynomial
open scoped Classical
variable {K I : Type} [Field K] {D : ℕ}

def onLine (a b : I → K) (p : MvPolynomial I K) : K[X] :=
  MvPolynomial.eval₂ Polynomial.C (fun i => Polynomial.C (a i)+X * Polynomial.C (b i)) p

theorem degree (a b : I → K) (p : MvPolynomial I K) :
    (onLine a b p).natDegree≤p.totalDegree := by
  rw [onLine,MvPolynomial.eval₂_eq]
  apply natDegree_sum_le_of_forall_le
  intro d hd
  apply (natDegree_C_mul_le _ _).trans
  apply (natDegree_prod_le _ _).trans
  apply le_trans _ (MvPolynomial.le_totalDegree hd)
  apply sum_le_sum
  intro i _
  apply natDegree_pow_le.trans
  have hn : (Polynomial.C (a i)+X * Polynomial.C (b i)).natDegree≤1 :=
    (natDegree_add_le _ _).trans <| max_le (by simp) (natDegree_mul_le.trans (by simp))
  exact (Nat.mul_le_mul_left _ hn).trans (Nat.mul_one _).le

theorem onLine_eval (a b : I → K) (p : MvPolynomial I K) (x : K) :
    (onLine a b p).eval x=MvPolynomial.eval (a+x • b) p := by
  rw [onLine,MvPolynomial.eval₂_eq,MvPolynomial.eval_eq]
  simp [eval_finsetSum,eval_prod,eval_pow,smul_eq_mul,mul_comm x]

theorem digits (h : D<ringChar K) :
    Function.Injective (fun i : Fin (D+1) => (i.val:K)) := by
  suffices ht : ∀ i j : Fin (D+1), i<j → (i.val:K)≠j.val by
    intro i j he
    rcases lt_trichotomy i j with hi|hi|hi
    · exact False.elim (ht _ _ hi he)
    · exact hi
    exact False.elim (ht _ _ hi he.symm)
  intro i j hij he
  have hs : (↑(j.val-i.val):K)=0 := by
    rw [Nat.cast_sub (le_of_lt hij),he,sub_self]
  have := Nat.le_of_dvd (Nat.sub_pos_of_lt hij) ((ringChar.spec K _).mp hs)
  omega

end Turaudit.Perturb
