module

public import Audit.PolyOps
public import Audit.SplitField
public import Mathlib.FieldTheory.IsAlgClosed.Basic

/-! Present each element of a finite extension by a polynomial of degree below the extension degree. An equality in this presentation has a quotient of bounded degree. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.LiftNames
open Finset Polynomial Local PolyName
open scoped Classical
variable {R E : Type} [Field R] [Field E] [Algebra R E] (B : PowerBasis R E)
    {d : ℕ} {p q : R[X]}

def rep (x : E) := (B.exists_eq_aeval x).choose

theorem rep_lt (x : E) : (rep B x).natDegree < B.dim := (B.exists_eq_aeval x).choose_spec.1

theorem rep_eval (x : E) : aeval B.gen (rep B x)=x := (B.exists_eq_aeval x).choose_spec.2.symm

theorem mod_eq (hp : p.natDegree≤d) (hq : q.natDegree≤d)
    (he : aeval B.gen p=aeval B.gen q) :
    ∃ s : R[X], s.natDegree≤d ∧ p=q+minpoly R B.gen*s := by
  by_cases h : p=q
  · exact ⟨0,by simp,by simp [h]⟩
  have h₁ : aeval B.gen (p-q)=0 := by rw [map_sub,he,sub_self]
  obtain ⟨s,hs⟩ := minpoly.dvd R B.gen h₁
  have hh : s ∣ p-q := by rw [hs]; exact dvd_mul_left _ _
  refine ⟨s,(natDegree_le_of_dvd hh (sub_ne_zero.mpr h)).trans
    ((natDegree_sub_le _ _).trans (max_le hp hq)),?_⟩
  rw [←hs,add_sub_cancel]

def root {K : Type} [Field K] (f : K[X]) : K :=
  if h : ∃ x, f.eval x=0 then h.choose else 0

theorem root_eq {K : Type} [Field K] [IsAlgClosed K] (f : K[X])
    (h : f.natDegree≠0) : f.eval (root f)=0 := by
  have hn : f.degree≠0 := fun e => h (by rw [natDegree, e];rfl)
  have he : ∃ x, f.eval x=0 := IsAlgClosed.exists_root f hn
  rw [root,dite_eq_left he]
  exact he.choose_spec

end Turaudit.LiftNames
