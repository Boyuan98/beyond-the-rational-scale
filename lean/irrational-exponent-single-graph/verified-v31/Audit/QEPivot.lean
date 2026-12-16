module

public import Audit.QEBranch

/-! Induction on the syntactic degree of a single nonzero equation. There is no induction on the number of other equations. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.QE
open Finset Polynomial
open scoped Classical
variable {R : Type} [CommRing R] {f p q : R[X]}

theorem no_zero (hf : f.natDegree=0) (S : Finset R[X]) (q : R[X]) (w : Env R) :
    ¬Pivot S q f w := by
  rintro ⟨hn,x,hx,_⟩
  have hd := natDegree_map_le (f:=w.φ) (p:=f)
  have he := eq_C_of_natDegree_eq_zero (show (f.map w.φ).natDegree=0 by omega)
  rw [he,eval_C] at hx
  exact hn (he.trans (by rw [hx,C_0]))

theorem pivot (f q : R[X]) (S : Finset R[X]) : Visible (Pivot S q f) := by
  induction f using WellFounded.induction (measure (fun a : R[X] => a.natDegree)).wf
      generalizing S with
  | h f ih =>
    by_cases hf : f.natDegree=0
    · exact (fixed False).iff fun w => (iff_false_intro (no_zero hf S q w)).symm
    have hd := Nat.pos_of_ne_zero hf
    have h₁ := (atom f.leadingCoeff).and
      (ih f.eraseLead (by change f.eraseLead.natDegree < f.natDegree
                          have := eraseLead_natDegree_le (f:=f)
                          omega) S)
    have h₂ := (single_visible hd q).and
      (all (fun p : ↥S => vanishes (rem hd p.val)))
    have h₃ := (atom f.leadingCoeff).not.and
      (any (fun p : ↥S => ih (rem hd p.val) (rem_lt hd _) (insert f S)))
    exact (h₁.or (h₂.or h₃)).iff fun w => (branch hd w q).symm

end Turaudit.QE
