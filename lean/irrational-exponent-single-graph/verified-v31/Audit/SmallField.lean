module

public import Audit.RecoverDegree

/-! Negative test, lines 626–637. A quartic over F₃ with derivative
zero at every base-field element, though the polynomial is irreducible. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.SmallField
open Polynomial Module
open Turaudit.Trace

abbrev F := ZMod 3
def M : F[X] := X^4 + (X^2 + C 2)

theorem degree : M.natDegree = 4 := by
  unfold M
  rw [natDegree_add_eq_left_of_natDegree_lt, natDegree_X_pow]
  apply lt_of_le_of_lt (natDegree_add_le _ _)
  rw [natDegree_X_pow,natDegree_C,natDegree_X_pow]
  decide

theorem eighth {K : Type*} [Field K] (h3 : (3 : K) = 0)
    {x : K} (h : x^4 + (x^2 + 2) = 0) : x^8 + 1 = 0 := by
  linear_combination (x^4 - x^2 - 1) * h + (x^2 + 1) * h3

theorem no_ninth {K : Type*} [Field K] (h3 : (3 : K) = 0)
    {x : K} (h : x^4 + (x^2 + 2) = 0) (h₉ : x^9 = x) : False := by
  have h₈ := eighth h3 h
  have hx : x = 0 := by linear_combination x * h3 - x * h₈ + h₉
  rw [hx] at h
  have hz : (1 : K) = 0 := by linear_combination h3 - h
  exact one_ne_zero hz

theorem irreducible : Irreducible M := by
  have hn : M ≠ 0 := by intro h; have := degree; rw [h,natDegree_zero] at this; omega
  have hu : ¬ IsUnit M := by
    intro hu
    have h := natDegree_eq_zero_of_isUnit hu
    rw [degree] at h
    omega
  apply (irreducible_iff_lt_natDegree_lt hn hu).mpr
  intro q _ hq hd
  rw [Finset.mem_Ioc, degree] at hq
  obtain ⟨r,_,hr,hrq⟩ := q.exists_monic_irreducible_factor (fun h =>
    hq.1.ne' (natDegree_eq_zero_of_isUnit h))
  have hq0 : q ≠ 0 := by intro e; rw [e,natDegree_zero] at hq; omega
  have hr₂ := (natDegree_le_of_dvd hrq hq0).trans hq.2
  let : Fact (Irreducible r) := ⟨hr⟩
  let K := AdjoinRoot r
  let : Module.Finite F K := (AdjoinRoot.powerBasis hr.ne_zero).finite
  let : Finite K := Module.finite_of_finite F
  let : Fintype K := Fintype.ofFinite K
  have hrank : finrank F K = r.natDegree := by
    rw [(AdjoinRoot.powerBasis hr.ne_zero).finrank,AdjoinRoot.powerBasis_dim]
  have hr₁ : 0 < r.natDegree := hrank ▸ finrank_pos (R := F) (M := K)
  have hcard : Fintype.card K = 3 ^ r.natDegree := by
    rw [Module.card_eq_pow_finrank (K := F), hrank, ZMod.card]
  let x : K := AdjoinRoot.root r
  have h₉ : x^9 = x := by
    rcases show r.natDegree = 1 ∨ r.natDegree = 2 by omega with e|e
    · have h := FiniteField.pow_card_pow 2 x
      rwa [hcard,e] at h
    · have h := FiniteField.pow_card x
      rwa [hcard,e] at h
  have h3 : (3 : K) = 0 := by
    simpa only [map_ofNat,map_zero] using congrArg (algebraMap F K) (show (3 : F) = 0 by decide)
  have heval := AdjoinRoot.mk_eq_zero.mpr (hrq.trans hd)
  rw [M,map_add,map_pow,AdjoinRoot.mk_X,map_add,map_pow,
    AdjoinRoot.mk_C,map_ofNat] at heval
  exact no_ninth h3 heval h₉

theorem eval_ne (b : F) : eval b M ≠ 0 := by
  simp only [M,eval_add,eval_pow,eval_X,eval_C]
  exact (by decide : ∀ t : ZMod 3, t^4+(t^2+2) ≠ 0) b

theorem eval_deriv (b : F) : eval b (derivative M) = 0 := by
  simp only [M,derivative_add,derivative_X_pow,derivative_C,eval_add,eval_mul,
    eval_C,eval_pow,eval_X,eval_zero]
  exact (by decide : ∀ t : ZMod 3, ((4 : ℕ) : F)*t^(4-1) + (((2 : ℕ) : F)*t^(2-1) + 0) = 0) b


/-- An actual extension of degree four in which the trace tests by themselves
cannot force degree ≤ 2. This is a test of a weakened argument only. -/
theorem counterexample :
    ∃ (K : Type) (_ : Field K) (_ : Algebra F K) (_ : Fintype K) (x z : K),
      Fintype.card K = 81 ∧ (minpoly F x).natDegree = 4 ∧ z^2 = -1 ∧ z^3 = -z ∧
      (∀ b : F, algebraMap F K b ≠ x) ∧ Identity F x z 0 0 := by
  let : Fact (Irreducible M) := ⟨irreducible⟩
  let K := AdjoinRoot M
  let : Module.Finite F K := (AdjoinRoot.powerBasis irreducible.ne_zero).finite
  let : Finite K := Module.finite_of_finite F
  let : Fintype K := Fintype.ofFinite K
  let x : K := AdjoinRoot.root M
  have h3 : (3 : K) = 0 := by
    simpa only [map_ofNat,map_zero] using congrArg (algebraMap F K) (show (3 : F) = 0 by decide)
  have h4 : x^4 + (x^2 + 2) = 0 := by
    have h := AdjoinRoot.mk_self (f := M)
    change AdjoinRoot.mk M (X^4 + (X^2 + C 2)) = 0 at h
    rw [map_add,map_pow,AdjoinRoot.mk_X,map_add,map_pow,AdjoinRoot.mk_C,map_ofNat] at h
    exact h
  have hr : finrank F K = 4 := by
    rw [(AdjoinRoot.powerBasis irreducible.ne_zero).finrank, AdjoinRoot.powerBasis_dim, degree]
  have hm : minpoly F x = M := by
    have hmon : M.Monic := by
      apply monic_X_pow_add
      apply lt_of_le_of_lt (degree_add_le _ _)
      rw [degree_X_pow,degree_C (by decide : (2 : F) ≠ 0)]
      norm_num
    symm
    exact minpoly.eq_of_irreducible_of_monic irreducible
      (by rw [AdjoinRoot.aeval_eq,AdjoinRoot.mk_self]) hmon
  have hx : ∀ b : F, algebraMap F K b ≠ x := by
    intro b he
    rw [← he] at h4
    apply eval_ne b
    simp only [M,eval_add,eval_pow,eval_X,eval_C]
    apply FaithfulSMul.algebraMap_injective F K
    simpa only [map_add,map_pow,map_ofNat,map_zero] using h4
  have hz : (x^4)^2 = -1 := by rw [← pow_mul]; exact eq_neg_of_add_eq_zero_left (eighth h3 h4)
  refine ⟨K, inferInstance, inferInstance, inferInstance, x, x^4,?_,?_,hz,?_,hx,?_⟩
  · rw [Module.card_eq_pow_finrank (K := F),hr,ZMod.card]
    decide
  · rw [hm,degree]
  · rw [pow_succ,hz,neg_one_mul]
  · intro b
    have hn : (finrank F K : F) ≠ 0 := by rw [hr]; decide
    have h := resolvent hn x b (hx b)
    rw [hm,eval_deriv,degree] at h
    have htr := (mul_eq_zero.mp h.symm).resolve_right (eval_ne b)
    have htt := (mul_eq_zero.mp htr).resolve_left (by decide)
    simp [htt]

end Turaudit.SmallField
