module

public import Audit.Separation
public import Mathlib.FieldTheory.Finite.Basic

/-! Orthogonal coordinates for any nonzero functional on a finite field.
The expansion uses dimensions via a cardinality argument, so it also
works when the original base field is a non-prime field. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Box
open Module Finset
open scoped Classical
variable {K L : Type*} [Field K] [Field L] [Algebra K L] {n : ℕ}

def Orth (T : L →ₗ[K] K) (e : Fin n → L) :=
  ∀ i j, i ≠ j → T (e i*e j) = 0
def UnitFrame (T : L →ₗ[K] K) (e : Fin n → L) :=
  Orth T e ∧ ∀ i, T (e i*e i) = 1
def Perp (T : L →ₗ[K] K) (e : Fin n → L) (x : L) :=
  ∀ i, T (e i*x) = 0

def extend (x : L) (e : Fin n → L) : Fin (n+1) → L :=
  Fin.cons (α:=fun _ => L) x e

theorem extend_orth {T : L →ₗ[K] K} {e : Fin n → L} {x : L}
    (ho : Orth T e) (h : Perp T e x) : Orth T (extend x e) := by
  intro i j
  cases i using Fin.cases <;> cases j using Fin.cases
  · exact fun h => (h rfl).elim
  · intro _
    rw [mul_comm]
    exact h _
  · exact fun _ => h _
  · exact fun hh => ho _ _ (fun he => hh (congrArg Fin.succ he))

variable [Fintype K] [Fintype L] {T : L →ₗ[K] K} {e : Fin n → L}

/-- Find a nonisotropic vector in the orthogonal complement. -/
theorem new_vector (hchar : (2 : K) ≠ 0) (hs : ∃ y, T y = 1)
    (ho : Orth T e) (he : ∀ i, T (e i*e i) ≠ 0)
    (hd : n < finrank K L) : ∃ x : L, Perp T e x ∧ T (x*x) ≠ 0 := by
  have hc : Fintype.card (Fin n → K) < Fintype.card L := by
    rw [Fintype.card_pi_const,Module.card_eq_pow_finrank (K:=K) (V:=L)]
    exact Nat.pow_lt_pow_right Fintype.one_lt_card hd
  obtain ⟨a,b,hab,h⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun x i => T (e i*x)) hc
  let u := a-b
  have hu : Perp T e u := by
    intro i
    rw [show u=a-b from rfl,mul_sub,map_sub,sub_eq_zero]
    exact congrFun h i
  obtain ⟨y,hy⟩ := hs
  let v := y/u
  have huv : T (u*v) = 1 := by rw [show v=y/u from rfl,mul_div_cancel₀ _ (sub_ne_zero.mpr hab),hy]
  let c := fun i => T (e i*v) / T (e i*e i)
  let w := v - ∑ i, c i • e i
  have hw : Perp T e w := by
    intro i
    unfold w
    rw [mul_sub,map_sub,sub_eq_zero,mul_sum,map_sum,sum_eq_single i]
    · rw [mul_smul_comm,map_smul,smul_eq_mul]
      exact (div_mul_cancel₀ _ (he i)).symm
    · intro j _ hji
      rw [mul_smul_comm,map_smul,ho i j (Ne.symm hji),smul_zero]
    · simp
  have huw : T (u*w) = 1 := by
    unfold w
    rw [mul_sub,map_sub,huv,mul_sum,map_sum,sum_eq_zero,sub_zero]
    intro i _
    rw [mul_smul_comm,map_smul,mul_comm,hu i,smul_zero]
  by_contra! hh
  have hu' := hh u hu
  have hw' := hh w hw
  have hh' := hh (u+w) (by intro i;rw [mul_add,map_add,hu i,hw i,add_zero])
  rw [add_mul,mul_add,mul_add,mul_comm w u,map_add,map_add,map_add,hu',hw',huw] at hh'
  apply hchar
  simpa [one_add_one_eq_two] using hh'

open Polynomial in
theorem binary {a b : K} (ha : a ≠ 0) (hb : b ≠ 0) (hodd : Fintype.card K % 2 = 1) :
    ∃ x y : K, a*x^2 + b*y^2 = 1 := by
  have hh : (Polynomial.C b * Polynomial.X^2 - Polynomial.C 1).degree = 2 := by
      rw [degree_sub_eq_left_of_degree_lt,degree_C_mul_X_pow _ hb]
      · norm_num
      rw [degree_C_mul_X_pow _ hb]
      simp
  have ha2 : (Polynomial.C a * Polynomial.X^2).degree = 2 := by
    rw [degree_C_mul_X_pow _ ha];norm_num
  obtain ⟨x,y,hxy⟩ := FiniteField.exists_root_sum_quadratic ha2 hh hodd
  refine ⟨x,y,?_⟩
  simpa [sub_eq_zero,← add_sub_assoc] using hxy

theorem frame (hchar : (2:K) ≠ 0) (hodd : Fintype.card K % 2 = 1)
    (hs : ∃ y, T y = 1) (hd : n < finrank K L) :
    ∃ e : Fin n → L, UnitFrame T e := by
  induction n with
  | zero =>
    exact ⟨Fin.elim0,fun i => Fin.elim0 i,fun i => Fin.elim0 i⟩
  | succ n ih =>
    obtain ⟨e,ho,he⟩ := ih (by omega)
    obtain ⟨u,hu,hua⟩ := new_vector hchar hs ho (fun i => by rw [he i];exact one_ne_zero)
      (by omega)
    have hne : ∀ i, T (extend u e i * extend u e i) ≠ 0 := by
      intro i
      cases i using Fin.cases
      · exact hua
      · next i => change T (e i*e i) ≠ 0;rw [he i];exact one_ne_zero
    obtain ⟨v,hv,hvb⟩ := new_vector hchar hs (extend_orth ho hu) hne hd
    obtain ⟨a,b,hab⟩ := binary hua hvb hodd
    let w := a • u + b • v
    have hw : Perp T e w := by
      intro i
      have hh : T (e i*v) = 0 := hv i.succ
      unfold w
      rw [mul_add,map_add,mul_smul_comm,mul_smul_comm,map_smul,map_smul,hu i,hh,
        smul_zero,smul_zero,add_zero]
    refine ⟨extend w e,extend_orth ho hw,?_⟩
    intro i
    cases i using Fin.cases
    · change T (w*w) = 1
      have huv : T (u*v) = 0 := hv 0
      unfold w
      simp only [add_mul,mul_add,smul_mul_assoc,mul_smul_comm,map_add,map_smul,
        smul_eq_mul, mul_comm v u,huv]
      convert hab using 1
      ring
    · exact he _

end Turaudit.Box
