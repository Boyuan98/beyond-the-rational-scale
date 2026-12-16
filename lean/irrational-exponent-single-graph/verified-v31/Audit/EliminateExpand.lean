module

public import Audit.EliminateExchange

/-! Expand a determinant with independent row weights. This is used twice, once at powers of the unknown and once with a coefficient isolated in one row. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Eliminate
open Finset Matrix
open scoped Classical
variable {K : Type} [Field K] {v : ℕ} {r : ℕ}

abbrev Rows (v r : ℕ) (K : Type) := Fin v → Fin r → Row v K
abbrev Weights (v r : ℕ) (K : Type) := Fin v → Fin r → K
abbrev Pick (v r : ℕ) := Fin v → Fin r

def atWeights (A : Rows v r K) (w : Weights v r K) : Matrix (Fin v) (Fin v) K :=
  of fun i => ∑ a, w i a • A i a

def atChoice (A : Rows v r K) (t : Pick v r) : Matrix (Fin v) (Fin v) K :=
  of fun i => A i (t i)

theorem expand (A : Rows v r K) (w : Weights v r K) :
    (atWeights A w).det =
      ∑ t : Pick v r, (∏ i, w i (t i)) * (atChoice A t).det := by
  let D := (detRowAlternating : (Fin v → K) [⋀^Fin v]→ₗ[K] K).toMultilinearMap
  change D (fun i => ∑ a, w i a • A i a) = _
  rw [D.map_sum (α:=fun _ => Fin r) (fun i a => w i a • A i a)]
  refine sum_congr rfl (fun t _ => ?_)
  exact D.map_smul_univ (fun i => w i (t i)) (fun i => A i (t i))

theorem exists_pick (A : Rows v r K) {w : Weights v r K} (h : (atWeights A w).det≠0) :
    ∃ t, (atChoice A t).det≠0 := by
  rw [expand] at h
  obtain ⟨t,_,ht⟩ := exists_ne_zero_of_sum_ne_zero h
  exact ⟨t,right_ne_zero_of_mul ht⟩

end Turaudit.Eliminate
