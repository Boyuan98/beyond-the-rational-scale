module

public import Audit.LiftRepresent
public import Audit.PolyFactor

/-! The divisibility test for one equation together with a single inequation. Root multiplicities are accounted for by the degree exponent. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.QE
open Finset Polynomial
open scoped Classical
variable {K : Type} [Field K] [IsAlgClosed K] {p q : K[X]}

theorem dvd_power (hn : p≠0) (h : ∀ x, p.eval x=0 → q.eval x=0) :
    p ∣ q^p.natDegree := by
  induction p using WellFounded.induction (measure (fun u : K[X] => u.natDegree)).wf with
  | h p ih =>
    by_cases hp : p.natDegree=0
    · rw [hp,pow_zero,← isUnit_iff_dvd_one]
      rw [eq_C_of_natDegree_eq_zero hp] at hn ⊢
      exact (isUnit_iff_ne_zero.mpr (fun e => hn (by rw [e,C_0]))).map Polynomial.C
    obtain ⟨x,f,rfl,_,hl,hf⟩ := PolyName.factor (Nat.pos_of_ne_zero hp) (IsAlgClosed.splits p)
    have hx : X-Polynomial.C x ∣ q := dvd_iff_isRoot.mpr (h x (by simp))
    have hu := ih f hl hf (fun z hz => h z (by rw [eval_mul,hz,mul_zero]))
    rw [natDegree_mul (X_sub_C_ne_zero x) hf,natDegree_X_sub_C,pow_add,pow_one]
    exact mul_dvd_mul hx hu

theorem single (hn : p≠0) (q : K[X]) :
    (∃ x, p.eval x=0 ∧ q.eval x≠0) ↔ ¬p ∣ q^p.natDegree := by
  constructor
  · rintro ⟨x,hx,hh⟩ ⟨a,ha⟩
    have he := congrArg (fun u : K[X] => u.eval x) ha
    simp [eval_pow,hx] at he
    exact hh he.1
  intro h
  by_contra! he
  exact h (dvd_power hn he)

end Turaudit.QE
