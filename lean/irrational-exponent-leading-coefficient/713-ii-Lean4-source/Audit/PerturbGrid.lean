module

public import Audit.PerturbLine

/-! Grid interpolation after an arbitrary surjective affine change. Enlarge one coordinate at a time, so no multivariate degree change theorem is needed. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Perturb
open Finset Polynomial
open scoped Classical
variable {K I : Type} [Field K] {D : ℕ}

theorem interpolate (h : D<ringChar K) {p : MvPolynomial I K} (hp : p.totalDegree≤D)
    (a b : I → K) (he : ∀ t : Fin (D+1), MvPolynomial.eval (a+(t.val:K) • b) p=0)
    (x : K) : MvPolynomial.eval (a+x • b) p=0 := by
  have hn : onLine a b p=0 := by
    apply eq_of_natDegree_lt_card_of_eval_eq _ _ (digits h)
    · intro i
      rw [onLine_eval,he,eval_zero]
    rw [Fintype.card_fin,natDegree_zero,max_eq_left (Nat.zero_le _)]
    exact Nat.lt_succ_of_le ((degree a b p).trans hp)
  rw [←onLine_eval,hn,eval_zero]

theorem update [DecidableEq I] (x : I → K) (i : I) (t : K) :
    Function.update x i t=Function.update x i 0+t • (Pi.single i 1 : I → K) := by
  funext j
  by_cases h : j=i
  · simp [h]
  simp [Function.update_of_ne h,Pi.single_eq_of_ne h]

theorem enlarge [DecidableEq I] (h : D<ringChar K) {p : MvPolynomial I K} (hp : p.totalDegree≤D)
    (a : I → K) (L : (I → K) →ₗ[K] (I → K))
    (hz : ∀ t : I → Fin (D+1), MvPolynomial.eval (a+L (fun i => ((t i).val:K))) p=0)
    (s : Finset I) (x : I → K) (hx : ∀ i∉s, ∃ t : Fin (D+1), x i=t.val) :
    MvPolynomial.eval (a+L x) p=0 := by
  induction s using Finset.induction_on generalizing x with
  | empty =>
    choose t ht using fun i => hx i (notMem_empty i)
    rw [show x=fun i => ((t i).val:K) from funext ht]
    exact hz t
  | insert i s _ ih =>
    have he (y : K) :
        a+L (Function.update x i y)=a+L (Function.update x i 0)+y • L (Pi.single i 1) := by
      rw [update x i y,map_add,map_smul,add_assoc]
    have ht (v : Fin (D+1)) : MvPolynomial.eval (a+L (Function.update x i (v.val:K))) p=0 := by
      apply ih
      intro j hj
      by_cases hh : j=i
      · exact ⟨v,by simp [hh]⟩
      rw [Function.update_of_ne hh]
      exact hx _ (by simp [hh,hj])
    have hb := interpolate h hp (a+L (Function.update x i 0)) (L (Pi.single i 1))
      (fun v => by rw [←he];exact ht v) (x i)
    rwa [←he,Function.update_eq_self] at hb

theorem grid [Fintype I] (h : D<ringChar K) {p : MvPolynomial I K} (hp : p.totalDegree≤D)
    (hn : p≠0) (a : I → K) (L : (I → K) →ₗ[K] (I → K)) (hs : Function.Surjective L)
    [Infinite K] :
    ∃ t : I → Fin (D+1), MvPolynomial.eval (a+L (fun i => ((t i).val:K))) p≠0 := by
  by_contra! he
  obtain ⟨y,hy⟩ := QE.anywhere p hn
  obtain ⟨x,hx⟩ := hs (y-a)
  have g := enlarge h hp a L he univ x (by simp)
  rw [hx,add_comm a,sub_add_cancel] at g
  exact hy g

end Turaudit.Perturb
