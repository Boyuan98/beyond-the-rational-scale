module

public import Audit.QERemainder
public import Audit.QERoots

/-! Specialized coefficient tests detect the zero polynomial. A single positive-degree equation and the inequation require just one further remainder. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.QE
open Finset Polynomial
open scoped Classical
variable {R : Type} [CommRing R] {f p q : R[X]}

theorem vanishes (f : R[X]) : Visible (fun w : Env R => f.map w.φ=0) := by
  have he : ∀ w : Env R, f.map w.φ=0 ↔ ∀ i∈f.support, w.φ (f.coeff i)=0 := by
    intro w
    constructor
    · intro h i _
      rw [←coeff_map,h,coeff_zero]
    intro h
    ext i
    rw [coeff_map,coeff_zero]
    by_cases hs : i∈f.support
    · exact h i hs
    rw [notMem_support_iff.mp hs,map_zero]
  refine ⟨f.support.image f.coeff,?_⟩
  intro x y hh
  dsimp only
  rw [he,he]
  exact forall_congr' fun i => forall_congr' fun h =>
    hh _ (mem_image_of_mem f.coeff h)

theorem erase {w : Env R} (h : w.φ f.leadingCoeff=0) :
    f.eraseLead.map w.φ=f.map w.φ := by
  have he := congrArg (Polynomial.map w.φ) (eraseLead_add_C_mul_X_pow f)
  simpa only [Polynomial.map_add,Polynomial.map_mul,map_C,h,C_0,zero_mul,add_zero] using he

theorem single_test (hf : 0<f.natDegree) (w : Env R) (hl : w.φ f.leadingCoeff≠0)
    (q : R[X]) :
    (∃ x, (f.map w.φ).eval x=0 ∧ (q.map w.φ).eval x≠0) ↔
      (rem hf (q^f.natDegree)).map w.φ≠0 := by
  have hdeg := natDegree_map_of_leadingCoeff_ne_zero w.φ hl
  have hn : f.map w.φ≠0 := fun e => hf.ne' (by rw [←hdeg,e,natDegree_zero])
  rw [single hn,Ne,←dvd_iff w hl hf,Polynomial.map_pow,hdeg]

theorem single_visible (hf : 0<f.natDegree) (q : R[X]) :
    Visible (fun w : Env R => w.φ f.leadingCoeff≠0 ∧
      ∃ x, (f.map w.φ).eval x=0 ∧ (q.map w.φ).eval x≠0) := by
  apply ((atom f.leadingCoeff).not.and (vanishes (rem hf (q^f.natDegree))).not).iff
  exact fun w => and_congr_right (fun h => (single_test hf w h q).symm)

end Turaudit.QE
