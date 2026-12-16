module

public import Audit.PolyName

/-! Bounded coefficient comparison, constants and nonvanishing of named leading coefficients. -/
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

theorem ext {K : Type} [Field K] {p q : K[X]} (hp : p.natDegree ≤ d)
    (hq : q.natDegree ≤ d) (h : ∀ i∈range (d+1), p.coeff i=q.coeff i) : p=q := by
  ext i
  by_cases hi : i≤d
  · exact h i (mem_range.mpr (by omega))
  rw [coeff_eq_zero_of_natDegree_lt (by omega : p.natDegree < i),
    coeff_eq_zero_of_natDegree_lt (by omega : q.natDegree < i)]

theorem constant {F : Type} [Field F] (φ : R → F) (h : φ 0=0) (x : R) :
    via φ (Polynomial.C x)=Polynomial.C (φ x) := by
  ext i
  rw [coeff h,coeff_C,coeff_C]
  split_ifs <;> simp [h]

theorem variable_poly {F : Type} [Field F] (φ : R → F) (h : φ 0=0) (ho : φ 1=1) :
    via φ (X:R[X])=X := by
  ext i
  rw [coeff h,coeff_X,coeff_X]
  split_ifs <;> simp [h,ho]

include g

theorem nonzero (hp : p≠0) : Witness Γ 3 (fun ω => via (θ ω) p≠0) := by
  apply (g.zero.both (g.nz (leadingCoeff_ne_zero.mpr hp))).map
  intro ω h he
  have hh := coeff h.1 p p.natDegree
  rw [he,coeff_zero] at hh
  exact h.2 hh.symm

theorem lead (hp : p.Monic) : Witness Γ 2 (fun ω =>
    (via (θ ω) p).coeff p.natDegree=1) := by
  apply (g.zero.both g.one).map
  intro ω h
  rw [coeff h.1,hp.coeff_natDegree,h.2]

theorem degree (hp : p.Monic) :
    Witness Γ 2 (fun ω => (via (θ ω) p).natDegree=p.natDegree) := by
  apply (lead g hp).map
  intro ω he
  exact le_antisymm (dim _ _) (le_natDegree_of_ne_zero (he ▸ one_ne_zero))

end Turaudit.PolyName
