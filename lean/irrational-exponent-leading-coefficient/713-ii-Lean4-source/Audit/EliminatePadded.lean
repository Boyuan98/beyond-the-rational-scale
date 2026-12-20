module

public import Audit.EliminateExpand
public import Audit.EliminateMax

/-! Extend a coefficient array with constant basis rows. The polynomial of a padded determinant has a nonzero coefficient, despite vanishing at the evaluated argument. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Eliminate
open Finset Matrix
open scoped Classical
variable {K : Type} [Field K] {v : ℕ} {r : ℕ} [NeZero r]

def augmented (t : Tag v) (A : Rows v r K) : Rows v r K :=
  fun i a => (t i).elim (A i a) (fun j => if a=0 then Pi.single j 1 else 0)

theorem padded (t : Tag v) (A : Rows v r K) (w : Weights v r K)
    (hw : ∀ i, w i 0=1) : atWeights (augmented t A) w=pad t (atWeights A w) := by
  ext i j
  cases he : t i with
  | none => simp [atWeights,augmented,pad,he]
  | some l => simp [atWeights,augmented,pad,he,apply_ite,ite_apply,hw]

omit [NeZero r] in
theorem highlight (A : Rows v r K) (w : Weights v r K) (j : Fin v) (a : Fin r) :
    atWeights A (Function.update w j (Pi.single a 1))=
      (atWeights A w).updateRow j (A j a) := by
  ext i l
  by_cases hi : i=j
  · subst i
    simp [atWeights,Pi.single_apply,ite_smul,ite_apply]
  simp [atWeights,updateRow_apply,hi]

theorem find (hv : 0<v) (A : Rows v r K) (w : Weights v r K)
    (hw : ∀ i, w i 0=1) (B : Row v K)
    (ha : ∀ i, atWeights A w i ⬝ᵥ B=0) (he : ∀ i, ∃ a, A i a ⬝ᵥ B≠0) :
    ∃ t : Tag v, (atWeights (augmented t A) w).det=0 ∧
      ∃ u, (atChoice (augmented t A) u).det≠0 := by
  choose a h using he
  obtain ⟨t,j,hj,hs,hn⟩ := singular hv (atWeights A w) (fun i => A i (a i)) B ha h
  refine ⟨t,by rw [padded t A w hw];exact hs,?_⟩
  apply exists_pick _ (w:=Function.update w j (Pi.single (a j) 1))
  rw [highlight,padded t A w hw]
  have h₁ : augmented t A j (a j)=A j (a j) := by simp [augmented,hj]
  rw [h₁]
  exact hn

end Turaudit.Eliminate
