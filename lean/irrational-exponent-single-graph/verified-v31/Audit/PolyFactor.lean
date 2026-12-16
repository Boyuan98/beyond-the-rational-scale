module

public import Audit.PolyOps
public import Mathlib.Algebra.Polynomial.Splits

/-! Recover a root of a named linear factor. Every factorisation used in the induction is taken before choosing the assignment. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.PolyName
open Finset Polynomial Local
open scoped Classical
variable {Ω : Type*} {Γ : Set (Ω → Prop)} {u v b d : ℕ}
    {R : Type} [Field R] {K : Ω → Type} [∀ ω, Field (K ω)]
    {θ : ∀ ω, R → K ω} {σ : ∀ ω, K ω ≃+* K ω}
variable (g : Fields Γ θ) {p q : R[X]}

theorem factor (hp : 0<p.natDegree) (hs : p.Splits) :
    ∃ x q, p=(X-Polynomial.C x)*q ∧ q.Splits ∧ q.natDegree<p.natDegree ∧ q≠0 := by
  have hn : p.degree≠0 := fun he => hp.ne' (by rw [natDegree,he];rfl)
  have hn' : p≠0 := fun he => hp.ne' (by rw [he,natDegree_zero])
  obtain ⟨x,hx⟩ := hs.exists_eval_eq_zero hn
  obtain ⟨q,rfl⟩ := dvd_iff_isRoot.mpr (show p.IsRoot x from hx)
  have hq := right_ne_zero_of_mul hn'
  refine ⟨x,q,rfl,splits_X_sub_C_mul_iff.mp hs,?_,hq⟩
  rw [natDegree_mul (X_sub_C_ne_zero x) hq,natDegree_X_sub_C]
  omega

include g

theorem linear (x : R) : Witness Γ 4 (fun ω =>
    via (θ ω) (X-Polynomial.C x)=X-Polynomial.C (θ ω x)) := by
  apply ((g.zero.both g.one).both (g.neg x)).map
  intro ω h
  ext i
  rw [coeff h.1.1,coeff_sub,coeff_sub,coeff_X,coeff_X,coeff_C,coeff_C]
  by_cases hi : i=0
  · subst i
    simp [h.2]
  by_cases he : 1=i
  · subst i
    simp [h.1.2]
  simp [he,hi,h.1.1]

theorem const_root (hp : p.natDegree=0) (hn : p≠0) :
    Witness Γ 3 (fun ω => ∀ x, (via (θ ω) p).eval x≠0) := by
  apply (nonzero g hn).map
  intro ω h x he
  have h₀ := (dim (θ ω) p).trans_eq hp
  have hh := eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero h₀)
  rw [hh,eval_C] at he
  exact h (hh.trans (by rw [he,C_0]))

end Turaudit.PolyName
