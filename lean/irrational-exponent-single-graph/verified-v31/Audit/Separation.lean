module

public import Audit.Coordinates
public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.Data.Sym.Card

/-! A smaller separation argument for §3.3.
Treat 1, T(y²), and the A linear forms T(bᵢ y) as A+2 independent features.
The multinomial expansion replaces the dimension bound for total-degree
polynomials and avoids all estimates involving the exponential function. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Trace
open Finset Module
open scoped Classical

variable {W I F L : Type*} [Fintype W] [Fintype I] [Field F] [Fintype F]

/-- A factorization of the identity matrix through a coordinate set gives a
cardinality bound. The constant term is kept as a separate coordinate. -/
theorem rank_one_more (A B : W → I → F)
    (h : ∀ x y, 1 - (∑ i, A x i * B y i) = if x = y then 1 else 0) :
    Fintype.card W ≤ Fintype.card I + 1 := by
  let φ : F × (I → F) → W → F := fun z y => z.1 - ∑ i, z.2 i * B y i
  have hsur : Function.Surjective φ := by
    intro f
    refine ⟨(∑ x, f x, fun i => ∑ x, f x * A x i),?_⟩
    funext y
    change (∑ x, f x) - (∑ i, (∑ x, f x * A x i)*B y i) = f y
    simp only [sum_mul,mul_assoc]
    rw [sum_comm (s := (univ : Finset I))]
    simp_rw [← mul_sum]
    rw [← sum_sub_distrib]
    calc
      _ = ∑ x, f x * (if x=y then 1 else 0) := by
        apply sum_congr rfl
        intro x _
        rw [← h,mul_sub,mul_one]
      _ = _ := by simp
  have hc := Fintype.card_le_of_surjective _ hsur
  rw [Fintype.card_prod,Fintype.card_fun,Fintype.card_fun,mul_comm,← pow_succ] at hc
  exact (Nat.pow_le_pow_iff_right Fintype.one_lt_card).mp hc

theorem feature_bound (a b : W → I → F)
    (h : ∀ x y, (∑ i, a x i * b y i) = 0 ↔ x = y) :
    Fintype.card W ≤ (Fintype.card I + (Fintype.card F - 1) - 1).choose
      (Fintype.card F-1) + 1 := by
  let n := Fintype.card F - 1
  have hn : 0 < n := Nat.sub_pos_of_lt Fintype.one_lt_card
  let D := (univ : Finset I).piAntidiag n
  let A := fun x (k : D) => (Nat.multinomial univ k.val : F)*(∏ i, a x i ^ k.val i)
  let B := fun y (k : D) => ∏ i, b y i ^ k.val i
  have hfac : ∀ x y, (∑ k, A x k * B y k) = (∑ i, a x i * b y i)^n := by
    intro x y
    rw [sum_pow_eq_sum_piAntidiag]
    rw [sum_subtype D (p := fun k => k ∈ D) (fun _ => Iff.rfl)]
    apply sum_congr rfl
    intro k _
    simp only [A,B,mul_pow,prod_mul_distrib,mul_assoc]
  have hm : Fintype.card W ≤ Fintype.card D + 1 := by
    apply rank_one_more A B
    intro x y
    rw [hfac]
    split
    · next he => rw [(h x y).mpr he,zero_pow hn.ne',sub_zero]
    · next he =>
        rw [FiniteField.pow_card_sub_one_eq_one _ (mt (h x y).mp he),sub_self]
  apply hm.trans
  apply Nat.add_le_add_right
  rw [Fintype.card_coe]
  unfold D
  rw [← map_sym_eq_piAntidiag,card_map]
  exact (card_le_univ _).trans (le_of_eq (Sym.card_sym_eq_choose n))

variable [Field L] [Algebra F L] [FiniteDimensional F L]

theorem separated_card (T : L →ₗ[F] F) (S : Finset L)
    (h : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → T ((y-x)^2) ≠ 0) :
    S.card ≤ 2^(finrank F L + Fintype.card F) := by
  let e := Module.finBasis F L
  let I := Option (Option (Fin (finrank F L)))
  let a : S → I → F := fun x i => match i with
    | none => T (x.val^2)
    | some none => 1
    | some (some j) => -(e.repr x.val j + e.repr x.val j)
  let b : S → I → F := fun y i => match i with
    | none => 1
    | some none => T (y.val^2)
    | some (some j) => T (e j * y.val)
  have hxy : ∀ x y : S, T (x.val*y.val) =
      ∑ i, e.repr x.val i * T (e i * y.val) := by
    intro x y
    have hh := congrArg (fun z => T (z*y.val)) (e.sum_repr x.val)
    simpa only [sum_mul,smul_mul_assoc,map_sum,map_smul,smul_eq_mul] using hh.symm
  have hdot : ∀ x y : S, (∑ i, a x i*b y i) = T ((y.val-x.val)^2) := by
    intro x y
    rw [Fintype.sum_option,Fintype.sum_option]
    simp only [a,b,mul_one,one_mul,neg_mul,add_mul,sum_neg_distrib,sum_add_distrib,← hxy]
    rw [show (y.val-x.val)^2 =
      x.val^2 + (y.val^2 - (x.val*y.val+x.val*y.val)) by ring,map_add,map_sub,map_add]
    rw [sub_eq_add_neg]
  have heq : ∀ x y : S, (∑ i, a x i*b y i) = 0 ↔ x=y := by
    intro x y
    rw [hdot]
    constructor
    · exact fun he => by
        by_contra hne
        exact h _ x.property _ y.property (fun hh => hne (Subtype.ext hh)) he
    rintro rfl
    simp
  have hd := feature_bound a b heq
  have hF : 1 < Fintype.card F := Fintype.one_lt_card
  have hc : Fintype.card I + (Fintype.card F - 1) - 1 = finrank F L + Fintype.card F := by
    simp only [I,Fintype.card_option,Fintype.card_fin];omega
  rw [hc,Fintype.card_coe] at hd
  exact hd.trans (Nat.choose_lt_two_pow _ _ (by omega))

theorem enough_evaluations {h A w : ℕ} (hA : 0 < A) (hh : 4096 < h)
    (hl : h^A ≤ w^4) (hu : w ≤ 2^(A+h)) : 2*A < h := by
  by_contra! he
  have hw : w ≤ (2^3)^A := hu.trans (by
    rw [← pow_mul]; exact Nat.pow_le_pow_right (by decide) (by omega))
  have hhi := hl.trans (Nat.pow_le_pow_left hw 4)
  rw [← pow_mul,mul_comm A, pow_mul] at hhi
  have ha := (Nat.pow_le_pow_iff_left hA.ne').mp hhi
  exact (not_le.mpr hh) ha

end Turaudit.Trace
