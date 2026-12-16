module

public import Audit.FiniteMoments
public import Mathlib.FieldTheory.Finite.Basic

/-! §6.2: only the constant and linear starting coefficients need
to be random. Each perturbation may be an arbitrary fixed function.
Two independent uniform variables on V = (Fin a → R) suffice. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Trials
open Finset
open scoped Classical

variable {R V T : Type*} [Field R] [AddCommGroup V] [Module R V]
  [Fintype R] [Fintype V] [Fintype T]

def Q (δ : R → V) (w : V × V) (x : R) := w.1 + x • w.2 + δ x

def bit (U : Finset V) (z : V) : ℝ := if z ∈ U then 1 else 0

def N (U : Finset V) (δ : R → V) (w : V × V) : ℝ := ∑ x, bit U (Q δ w x)

omit [Fintype R] in
theorem pairs (δ : R → V) {x y : R} (hne : x ≠ y) :
    Function.Bijective (fun w => (Q δ w x,Q δ w y)) := by
  refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨?_,rfl⟩
  rintro ⟨a,b⟩ ⟨c,d⟩ he
  obtain ⟨hx,hy⟩ := Prod.mk.inj he
  change a+x • b+δ x=c+x • d+δ x at hx
  change a+y • b+δ y=c+y • d+δ y at hy
  have h : (x-y) • b = (x-y) • d := by
    rw [sub_smul,sub_smul,← add_sub_add_left_eq_sub (x • b) (y • b) a,
      add_right_cancel hx,add_right_cancel hy,add_sub_add_left_eq_sub]
  have hb := (smul_right_injective V (sub_ne_zero.mpr hne)) h
  rw [hb] at hx
  exact Prod.ext (add_right_cancel (add_right_cancel hx)) hb

omit [Fintype R] [AddCommGroup V] in
theorem bits (U : Finset V) : (∑ z, bit U z) = (U.card:ℝ) := by
  simp [bit]

omit [Fintype R] in
theorem marginal (U : Finset V) (δ : R → V) (x : R) :
    (∑ w, bit U (Q δ w x)) = (Fintype.card V:ℝ)*U.card := by
  rw [Fintype.sum_prod_type,sum_comm]
  have hs : ∀ b : V, (∑ a, bit U (Q δ (a,b) x)) = (U.card:ℝ) := by
    intro b
    let e := (Equiv.addRight (x • b)).trans (Equiv.addRight (δ x))
    exact (e.sum_comp (bit U)).trans (bits U)
  simp [hs]

omit [Fintype R] in
theorem two (U : Finset V) (δ : R → V) (x y : R) :
    (∑ w, bit U (Q δ w x)*bit U (Q δ w y)) ≤
      (U.card:ℝ)^2 + (if x=y then (Fintype.card V:ℝ)*U.card else 0) := by
  by_cases he : x=y
  · subst y
    have hh : ∀ z, bit U z * bit U z = bit U z := by intro z;unfold bit;split <;> simp
    simp only [hh,marginal,ite_true]
    exact le_add_of_nonneg_left (sq_nonneg _)
  rw [ite_eq_right he,add_zero]
  let e := Equiv.ofBijective _ (pairs δ he)
  apply le_of_eq
  apply (e.sum_comp (fun z => bit U z.1 * bit U z.2)).trans
  rw [Fintype.sum_prod_type]
  simp_rw [← mul_sum,bits]
  rw [← sum_mul,bits,sq]

theorem first (U : Finset V) (δ : R → V) :
    (∑ w, N U δ w) = (Fintype.card R:ℝ)*(Fintype.card V*U.card:ℝ) := by
  unfold N
  rw [sum_comm]
  simp [marginal]

theorem second (U : Finset V) (δ : R → V) :
    (∑ w, N U δ w ^ 2) ≤ ((Fintype.card R:ℝ)*U.card)^2 +
      (Fintype.card R:ℝ)*(Fintype.card V*U.card:ℝ) := by
  unfold N
  simp_rw [sq,sum_mul,mul_sum]
  rw [sum_comm]
  calc
    _ ≤ ∑ x : R, ∑ y : R, ((U.card:ℝ)^2 +
        (if x=y then (Fintype.card V:ℝ)*U.card else 0)) := by
      apply sum_le_sum
      intro x _
      rw [sum_comm]
      exact sum_le_sum fun y _ => two U δ x y
    _ = _ := by simp [sum_add_distrib];ring

theorem variance (U : Finset V) (δ : R → V) :
    (∑ w, ((Fintype.card V:ℝ)*N U δ w - (Fintype.card R:ℝ)*U.card)^2) ≤
      (Fintype.card V:ℝ)^3*((Fintype.card R:ℝ)*U.card) := by
  simp only [sub_sq,mul_pow,sum_add_distrib,sum_sub_distrib,← sum_mul,← mul_sum,first,
    sum_const,card_univ,Fintype.card_prod,nsmul_eq_mul,Nat.cast_mul]
  have h := mul_le_mul_of_nonneg_left (second U δ) (sq_nonneg (Fintype.card V:ℝ))
  linarith

theorem all_trials (U : Finset V) (D : T → R → V)
    (hsize : 4*Fintype.card T*Fintype.card V < Fintype.card R*U.card) :
    ∃ w : V × V, ∀ t, (Fintype.card R:ℝ)*U.card ≤ 2*Fintype.card V*N U (D t) w := by
  let q : ℝ := Fintype.card R
  let m : ℝ := Fintype.card V
  let u : ℝ := U.card
  let f := fun w t => (m*N U (D t) w - q*u)^2
  have hm : 0 < m := by unfold m;positivity
  have hs : 4*Fintype.card T*m < q*u := by unfold m q u;exact_mod_cast hsize
  have hqu : 0 < q*u := lt_of_le_of_lt (by positivity) hs
  by_contra! h
  have low : ∀ w, (q*u)^2 ≤ 4*(∑ t, f w t) := by
    intro w
    obtain ⟨t,ht⟩ := h w
    have h₁ : f w t ≤ ∑ i, f w i := single_le_sum (f:=f w) (fun _ _ => sq_nonneg _) (mem_univ t)
    apply le_trans _ (mul_le_mul_of_nonneg_left h₁ (by norm_num : (0:ℝ) ≤ 4))
    change 2*m*N U (D t) w < q*u at ht
    unfold f
    nlinarith [mul_nonneg (sub_nonneg.mpr ht.le) hqu.le]
  have h₂ := sum_le_sum (s:=univ) (fun w _ => low w)
  rw [← mul_sum,sum_comm] at h₂
  have h₃ := sum_le_sum (s:=univ) (fun i _ => variance U (D i))
  have h₄ := h₂.trans (mul_le_mul_of_nonneg_left h₃ (by norm_num))
  simp only [sum_const,nsmul_eq_mul,card_univ,Fintype.card_prod,Nat.cast_mul] at h₄
  change (m*m)*(q*u)^2 ≤ 4*((Fintype.card T:ℝ)*(m^3*(q*u))) at h₄
  linarith [mul_lt_mul_of_pos_right hs (mul_pos (sq_pos_of_pos hm) hqu)]

end Turaudit.Trials
