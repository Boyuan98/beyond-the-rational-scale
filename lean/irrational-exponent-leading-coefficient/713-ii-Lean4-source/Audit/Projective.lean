module

public import Audit.Incidence
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.LinearCombination

/-! Elementary projective-plane facts over an arbitrary field.
A representation may have extra incidences: only distinct representatives up
to scaling and vanishing on the specified incidences will ever be used. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.PG
open Module
open scoped Classical

variable {K V P L : Type*} [Field K] [AddCommGroup V] [Module K V]

structure Reps (K V P L : Type*) [Field K] [AddCommGroup V] [Module K V] where
  pt : P → V
  ln : L → (V →ₗ[K] K)
  pt0 : ∀ x, pt x ≠ 0
  ln0 : ∀ x, ln x ≠ 0
  pt_inj : ∀ x y (c : K), pt x = c • pt y → x=y
  ln_inj : ∀ x y (c : K), ln x = c • ln y → x=y

def onLine (r : Reps K V P L) (x : P) (l : L) := r.ln l (r.pt x) = 0

theorem independent2 (r : Reps K V P L) {x y : P} (h : x ≠ y)
    {a b : K} (e : a • r.pt x + b • r.pt y = 0) : a=0 ∧ b=0 := by
  have ha : a=0 := by
    by_contra hn
    apply h (r.pt_inj x y (-(a⁻¹*b)) _)
    have ee := congrArg (fun z : V => a⁻¹ • z) (eq_neg_of_add_eq_zero_left e)
    simpa [smul_smul,hn] using ee
  rw [ha,zero_smul,zero_add] at e
  exact ⟨ha,(smul_eq_zero.mp e).resolve_right (r.pt0 y)⟩

variable [FiniteDimensional K V]

omit [FiniteDimensional K V] in
theorem linear (r : Reps K V P L) (dim : finrank K V=3) : Inc.Linear (onLine r) := by
  intro x y j k ne h₁ h₂ h₃ h₄
  unfold onLine at h₁ h₂ h₃ h₄
  have ex : ∃ u, r.ln j u ≠ 0 := by
    by_contra! hc
    exact r.ln0 j (LinearMap.ext hc)
  obtain ⟨u,hu⟩ := ex
  have li : LinearIndependent K ![r.pt x, r.pt y, u] := by
    apply Fintype.linearIndependent_iff.mpr
    intro f hf
    rw [Fin.sum_univ_three] at hf
    change f 0 • r.pt x + f 1 • r.pt y + f 2 • u = 0 at hf
    have h := congrArg (r.ln j) hf
    simp [h₁,h₂,hu] at h
    rw [h,zero_smul,add_zero] at hf
    obtain ⟨ha,hb⟩ := independent2 r ne hf
    intro i
    fin_cases i <;> assumption
  symm
  apply r.ln_inj k j (r.ln k u / r.ln j u)
  apply LinearMap.ext_on_range (li.span_eq_top_of_card_eq_finrank (by simp [dim]))
  intro i
  fin_cases i <;> simp [h₁,h₂,h₃,h₄,hu]

/-- A basis of coordinate forms with triangular testing vectors. -/
structure Axes (K V : Type*) [Field K] [AddCommGroup V] [Module K V] where
  a : V →ₗ[K] K
  b : V →ₗ[K] K
  d : V →ₗ[K] K
  v : V
  o : V
  w : V
  av : a v = 0
  bv : b v = 0
  dv : d v ≠ 0
  ao : a o ≠ 0
  bo : b o = 0
  do' : d o = 0
  aw : a w = 0
  bw : b w ≠ 0

def phi (T : Axes K V) : V →ₗ[K] (Fin 3 → K) :=
  LinearMap.pi (φ:=fun _ : Fin 3 => K) ![T.a,T.b,T.d]

omit [FiniteDimensional K V] in
theorem surj (T : Axes K V) : Function.Surjective (phi T) := by
  intro f
  refine ⟨(f 0/T.a T.o) • T.o + (f 1/T.b T.w) • T.w +
    ((f 2-(f 1/T.b T.w)*T.d T.w)/T.d T.v) • T.v, ?_⟩
  funext i
  fin_cases i <;> simp [phi,T.av,T.bv,T.dv,T.ao,T.bo,T.do',T.aw,T.bw]

theorem inj (T : Axes K V) (dim : finrank K V=3) : Function.Injective (phi T) :=
  (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by simp [dim])).mpr (surj T)

theorem decompose (T : Axes K V) (dim : finrank K V=3) (l : V →ₗ[K] K) :
    ∃ m n t : K, ∀ x : V, l x = m*T.a x + n*T.b x + t*T.d x := by
  refine ⟨l T.o / T.a T.o, (l T.w - (l T.v/T.d T.v)*T.d T.w)/T.b T.w, l T.v/T.d T.v,?_⟩
  intro x
  let y := (T.a x/T.a T.o) • T.o + (T.b x/T.b T.w) • T.w +
    ((T.d x-(T.b x/T.b T.w)*T.d T.w)/T.d T.v) • T.v
  have he : x=y := by
    apply inj T dim
    funext i
    fin_cases i <;> simp [phi,y,T.av,T.bv,T.dv,T.ao,T.bo,T.do',T.aw,T.bw]
  conv_lhs => rw [he]
  simp only [y,map_add,map_smul,smul_eq_mul]
  ring

end Turaudit.PG
