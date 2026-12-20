module

public import Audit.VectorFrame
public import Audit.CatalogValues

/-! Read the two ordinary collinearities of a leaf, using the two distinguished lines through the frame point for the denominator checks. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Vectors
open Finset PG Module Matrix
open scoped Classical
open Catalog
variable {A X E P L : Type} {M : Model} {u : Script A X E P L} (d : Diagram M u)

def onA (e : E) (b : Bool) : Dot X E P := if b then .anchor else .leaf e false

def onB (u : Script A X E P L) (e : E) (b : Bool) := if b then u.tree.second e else u.tree.first e

theorem sideA (e : E) (b : Bool) :
    d.l (.frame .A) (d.p (onA e b))=0 := by
  apply d.frame
  cases b <;> rfl

theorem sideA_zero (e : E) (b : Bool) :
    d.chart.a (d.p (onA e b))=0 := (d.a _).mpr (sideA d e b)

theorem sideA_nonzero (e : E) (b : Bool) :
    d.chart.b (d.p (onA e b))≠0 := by
  intro h
  exact d.unique (by cases b <;> simp [onA]) (by simp)
    d.vA (sideA d e b) d.vB ((d.b _).mp h)

theorem sideC (e : E) : d.chart.a (d.p (.leaf e true)) + d.chart.b (d.p (.leaf e true))=0 := by
  rw [←d.c]
  exact d.frame (x:=.leaf e true) (f:=.C) rfl

theorem sideC_nonzero (e : E) : d.chart.a (d.p (.leaf e true))≠0 := by
  intro h
  have hb := sideC d e
  rw [h,zero_add] at hb
  exact d.unique (by simp) (by simp) d.vA
    (show d.l (.frame .A) (d.p (.leaf e true))=0 from (d.a _).mp h)
    d.vB ((d.b _).mp hb)

theorem seenA (e : E) (b : Bool) : d.l (.leaf e b) (d.p (onA e b))=0 := by
  apply d.inc
  cases b <;> exact .inl rfl

theorem seenB (e : E) (b : Bool) : d.l (.leaf e b) (d.p (.name (onB u e b)))=0 := by
  apply d.inc
  cases b <;> exact .inr (.inl rfl)

theorem seenC (e : E) (b : Bool) : d.l (.leaf e b) (d.p (.leaf e true))=0 := by
  apply d.inc
  cases b <;> exact .inr (.inr rfl)

theorem seenV (e : E) (b : Bool) : d.l (.leaf e b) d.chart.v≠0 := by
  rw [d.v]
  exact d.unique (by simp) (by simp) (d.nameB (onB u e b)) d.vB (seenB d e b)

theorem add_line (e : E) (b : Bool) :
    d.value (onB u e b) = PG.left d.chart (d.p (onA e b))+
      PG.right d.chart (d.p (.leaf e true)) :=
  addition d.chart (sideC_nonzero d e) (sideC d e)
    (observer d.chart M.dim _ (sideA_zero d e b) (sideA_nonzero d e b)
      (d.b0 _) (d.a0 _) (seenV d e b) (seenA d e b) (seenB d e b) _ (seenC d e b))

theorem subtract (e : E) :
    PG.left d.chart (d.p (.leaf e false))-PG.left d.chart (d.p .anchor) =
    d.value (u.tree.first e)-d.value (u.tree.second e) := by
  have h₁ := add_line d e false
  have h₂ := add_line d e true
  simp only [onA,onB,Bool.false_eq_true,↓reduceIte] at h₁ h₂
  rw [h₁,h₂,add_sub_add_right_eq_sub]

end Turaudit.Vectors
