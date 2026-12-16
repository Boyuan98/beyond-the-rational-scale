module

public import Audit.VectorLeaves

/-! The transformed main line is the join of the two specified fractions. Its left value uses the companion leaf only through the common C-point. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Vectors
open Finset PG Module Matrix
open scoped Classical
open Catalog
variable {A X E P L : Type} {M : Model} {u : Script A X E P L} (d : Diagram M u)

def leafLine {K : Type} [Field K] (a b : K) : Vec K :=
  ![a,0,1] ⨯₃ ![b,1,0]

def camera (t δ : M.K) (hδ : δ≠0) :=
  frame d.chart (PG.left d.chart (d.p .anchor)) t δ M.dim hδ

theorem leaf_line (t δ : M.K) (hδ : δ≠0) (e : E) :
    Rel (leafLine ((d.value (u.tree.first e)-d.value (u.tree.second e))/δ)
      ((d.value (u.tree.first e)-t)/δ))
      (covector (camera d t δ hδ) (d.l (.leaf e false))) := by
  let U := camera d t δ hδ
  have ha := left_frame d.chart (PG.left d.chart (d.p .anchor)) t δ M.dim hδ
    (sideA_zero d e false) (sideA_nonzero d e false)
  change Rel ![(PG.left d.chart (d.p (.leaf e false)) - PG.left d.chart (d.p .anchor))/δ,0,1]
    (U (d.p (.leaf e false))) at ha
  rw [subtract] at ha
  have hb := right_frame d.chart (PG.left d.chart (d.p .anchor)) t δ M.dim hδ
    (d.a0 (u.tree.first e)) (d.b0 _)
  have hn : d.pt (.leaf e false)≠d.pt (.name (u.tree.first e)) :=
    fun h => by have := d.pi h; contradiction
  refine (points M.r U).merge hn ha hb ((lines M.r U).1 (d.ln (.leaf e false))) ?_ ?_
  · rw [dotProduct_comm]
    exact (covector_eval U _ _).trans (seenA d e false)
  · rw [dotProduct_comm]
    exact (covector_eval U _ _).trans (seenB d e false)

end Turaudit.Vectors
