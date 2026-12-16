module

public import Audit.FiniteMoments
public import Audit.Incidence

/-! An affine replacement for the projective mixing estimate in §4.3.
Only nonvertical lines are used. No geometry or spectral hypothesis. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Affine
open Finset
open scoped Classical
variable {K : Type*} [Field K]

def On (x l : K × K) : Prop := x.2 = l.1*x.1+l.2

theorem intercept {x l : K × K} (h : On x l) : l.2 = x.2-l.1*x.1 := by
  unfold On at h
  rw [h,add_sub_cancel_left]

theorem xs {x y l : K × K} (hn : x ≠ y) (hx : On x l) (hy : On y l) : x.1 ≠ y.1 := by
  intro h
  apply hn
  exact Prod.ext h (by rw [show x.2=_ from hx,show y.2=_ from hy,h])

theorem slope {x y l : K × K} (hn : x ≠ y) (hx : On x l) (hy : On y l) :
    l.1 = (x.2-y.2)/(x.1-y.1) := by
  apply (eq_div_iff (sub_ne_zero.mpr (xs hn hx hy))).2
  rw [show x.2=_ from hx,show y.2=_ from hy]
  ring

theorem linear : Inc.Linear (On (K:=K)) := by
  intro x y l m hn h₁ h₂ h₃ h₄
  have ha := (slope hn h₁ h₂).trans (slope hn h₃ h₄).symm
  exact Prod.ext ha (by rw [intercept h₁,intercept h₃,ha])

def A (x l : K × K) : ℝ := if On x l then 1 else 0

variable [Fintype K]
def hit (P : Finset (K × K)) (l : K × K) : ℝ := ∑ x ∈ P, A x l

theorem row (x : K × K) : (∑ l, A x l) = Fintype.card K := by
  have hm : ∀ a b : K, On x (a,b) ↔ b = x.2-a*x.1 := by
    intro a b
    constructor
    · exact fun h => intercept h
    rintro rfl
    unfold On
    simp
  rw [Fintype.sum_prod_type]
  simp [A,hm]

theorem row_sq (x y : K × K) :
    (∑ l, A x l*A y l) ≤ 1 + (if x=y then (Fintype.card K:ℝ) else 0) := by
  by_cases hxy : x = y
  · subst y
    have he : ∀ l, A x l*A x l = A x l := by intro l;unfold A;split <;> simp
    simp only [he,row,ite_true]
    linarith
  rw [ite_eq_right hxy,add_zero]
  by_cases h : ∃ l, On x l ∧ On y l
  · obtain ⟨m,hx,hy⟩ := h
    rw [sum_eq_single m]
    · simp [A,hx,hy]
    · intro l _ hn
      unfold A
      split <;> split
      · next ha hb => exact (hn (linear hxy ha hb hx hy)).elim
      all_goals simp
    · simp
  · rw [sum_eq_zero]
    · norm_num
    intro l _
    unfold A
    split <;> split
    · next ha hb => exact (h ⟨l,ha,hb⟩).elim
    all_goals simp

theorem first (P : Finset (K × K)) :
    (∑ l, hit P l) = (P.card:ℝ)*Fintype.card K := by
  unfold hit
  rw [sum_comm]
  simp [row]

theorem second (P : Finset (K × K)) :
    (∑ l, hit P l^2) ≤ (P.card:ℝ)^2 + P.card*(Fintype.card K:ℝ) := by
  unfold hit
  simp_rw [sq,sum_mul,mul_sum]
  rw [sum_comm]
  calc
    _ ≤ ∑ x ∈ P, ∑ y ∈ P, (1 + (if x=y then (Fintype.card K:ℝ) else 0)) := by
      apply sum_le_sum
      intro x _
      rw [sum_comm]
      exact sum_le_sum fun y _ => row_sq x y
    _ = _ := by
      simp [sum_add_distrib]

theorem variance (P : Finset (K × K)) :
    (∑ l, (hit P l - (P.card:ℝ)/Fintype.card K)^2) ≤ (P.card:ℝ)*Fintype.card K := by
  have hp : (0:ℝ) < Fintype.card K := by exact_mod_cast Fintype.card_pos
  have he : (∑ l, (hit P l - (P.card:ℝ)/Fintype.card K)^2) =
      (∑ l, hit P l ^ 2) - (P.card:ℝ)^2 := by
    simp only [sub_sq,sum_add_distrib,sum_sub_distrib,← sum_mul,← mul_sum,first,
      sum_const,card_univ,Fintype.card_prod,nsmul_eq_mul,Nat.cast_mul]
    field_simp
    ring
  rw [he]
  linarith [second P]

theorem mixing (P L : Finset (K × K)) :
    ((∑ l ∈ L, hit P l) - (P.card:ℝ)*L.card/Fintype.card K)^2 ≤
      (Fintype.card K:ℝ)*P.card*L.card := by
  let f := fun l => hit P l - (P.card:ℝ)/Fintype.card K
  have hsum : (∑ l ∈ L, f l) = (∑ l ∈ L, hit P l) - (P.card:ℝ)*L.card/Fintype.card K := by
    simp only [f,sum_sub_distrib,sum_const,nsmul_eq_mul]
    ring
  rw [← hsum]
  have h := sum_sq_le_sum_mul_sum_of_sq_le_mul L
    (f:=fun _ => (1:ℝ)) (g:=fun l => f l^2) (r:=f)
    (fun _ _ => zero_le_one) (fun _ _ => sq_nonneg _) (fun _ _ => by rw [one_mul])
  have hv : (∑ l ∈ L, f l^2) ≤ (P.card:ℝ)*Fintype.card K :=
    (sum_le_sum_of_subset_of_nonneg (subset_univ L) (fun _ _ _ => sq_nonneg _)).trans (variance P)
  simp only [sum_const,nsmul_eq_mul,mul_one] at h
  exact h.trans ((mul_le_mul_of_nonneg_left hv (Nat.cast_nonneg L.card)).trans (le_of_eq (by ring)))

end Turaudit.Affine
