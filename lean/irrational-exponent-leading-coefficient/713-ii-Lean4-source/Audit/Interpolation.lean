module

public import Mathlib.FieldTheory.Finite.Trace
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith

/-! Interpolation, cancellation and the low-degree numerator in §3.
The conclusion deliberately needs no nonvanishing of the auxiliary factor
at the sample points. It is nonzero as a polynomial by its degree. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Trace
open Polynomial Finset
variable {F L : Type*} [Field F] [Field L] [Algebra F L]

theorem interpolation [Fintype F] {M U V : F[X]} {c : F} {s : ℕ}
    (hs : 0 < s) (hm : 0 < M.natDegree) (hsep : M.Separable)
    (hu : U.natDegree < s) (hv : V.natDegree < s)
    (hcard : M.natDegree + s - 1 < Fintype.card F)
    (he : ∀ b : F, eval b (derivative M * (X^s - C c + V)) =
      eval b (M * (C (M.natDegree : F) * U))) :
    M ∣ X^s - C c + V ∧ M.natDegree ≤ s := by
  let Q := X^s - C c + V
  have hq : Q.natDegree = s := by
    unfold Q
    rw [natDegree_add_eq_left_of_natDegree_lt, natDegree_X_pow_sub_C]
    rwa [natDegree_X_pow_sub_C]
  have h1 : (derivative M * Q).natDegree ≤ M.natDegree + s - 1 :=
    natDegree_mul_le.trans (by rw [hq]; have := natDegree_derivative_le M; omega)
  have h2 : (M * (C (M.natDegree : F) * U)).natDegree ≤ M.natDegree + s - 1 :=
    natDegree_mul_le.trans (by
      have h : (C (M.natDegree : F) * U).natDegree ≤ U.natDegree := natDegree_C_mul_le _ _
      omega)
  have heq : derivative M * Q = M * (C (M.natDegree : F) * U) :=
    eq_of_natDegree_lt_card_of_eval_eq _ _ (f := id) Function.injective_id he
      ((max_le h1 h2).trans_lt hcard)
  have hd : M ∣ Q := ((separable_def M).mp hsep).dvd_of_dvd_mul_left
    (show M ∣ derivative M * Q by rw [heq]; exact dvd_mul_right _ _)
  have hne : Q ≠ 0 := by
    intro hz
    rw [hz,natDegree_zero] at hq
    omega
  exact ⟨hd,(natDegree_le_of_dvd hd hne).trans hq.le⟩

def numerator (T : L →ₗ[F] F) (u z : L) (s : ℕ) : F[X] :=
  ∑ i ∈ range s, C (T (u*z^i)) * X^(s-1-i)

theorem numerator_degree (T : L →ₗ[F] F) (u z : L) {s : ℕ} (hs : 0 < s) :
    (numerator T u z s).natDegree < s := by
  suffices h : (numerator T u z s).natDegree ≤ s-1 by omega
  unfold numerator
  apply natDegree_sum_le_of_forall_le
  intro i _
  apply (natDegree_C_mul_le _ _).trans
  rw [natDegree_X_pow]
  omega

theorem numerator_eval (T : L →ₗ[F] F) (u z : L) (s : ℕ) (c b : F)
    (hc : z^s = algebraMap F L c) (hz : algebraMap F L b ≠ z) :
    eval b (numerator T u z s) = (b^s - c) * T (u / (algebraMap F L b - z)) := by
  have hsum : ∑ i ∈ range s, z^i * (algebraMap F L b)^(s-1-i) =
      ((algebraMap F L b)^s - z^s) / (algebraMap F L b - z) := by
    rw [eq_div_iff (sub_ne_zero.mpr hz)]
    have h := (Commute.all z (algebraMap F L b)).geom_sum₂_mul s
    rw [← neg_sub z (algebraMap F L b), mul_neg, h, neg_sub]
  have hval : (b^s - c) • (u / (algebraMap F L b - z)) =
      ∑ i ∈ range s, b^(s-1-i) • (u*z^i) := by
    simp only [Algebra.smul_def,map_sub,map_pow,← hc]
    rw [show ∑ i ∈ range s, (algebraMap F L b)^(s-1-i)*(u*z^i) =
        u * ∑ i ∈ range s, z^i * (algebraMap F L b)^(s-1-i) from by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro i _
          ring,hsum]
    ring
  rw [← smul_eq_mul,← map_smul,hval,map_sum]
  simp only [numerator,eval_finsetSum,eval_mul,eval_C,eval_pow,eval_X,map_smul,smul_eq_mul]
  apply Finset.sum_congr rfl
  intro i _
  ring

end Turaudit.Trace
