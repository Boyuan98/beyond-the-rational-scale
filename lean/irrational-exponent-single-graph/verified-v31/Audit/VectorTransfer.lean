module

public import Audit.VectorCost

/-! Uniform costs of moving representatives and evaluating the two ratios at a leaf. These tests only use ordinary field formulas and comparisons. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Vectors
open Finset PG Module Matrix
open scoped Classical
open Symbols Compare
variable {U Z Y : Type} {f : Compare.Labels U Z} {V : Finset U} [Fintype Y]
    (D : Data f V Y)

theorem move_cost {x y : Vec (Carrier D)} (h : Rel x y) (hx : x≠0) :
    Cost f 21441 (fun w => ∀ v, Rel (via (val D w) y) v → v≠0 → Rel (via (val D w) x) v) := by
  apply ((cross_zero D x y).both (vector_zero D x)).map
  intro w hw v hy hv
  exact (cross_rel (mt hw.2.mp hx) (hy.to_ne hv) (hw.1.mpr h.cross_zero)).trans hy

def base := (basis D).val

theorem base_ne : (base D).1≠(base D).2 := (basis D).property

def frac (x y : ↥V) := coord D (base D) (base_ne D) x y

def source (x y : ↥V) := leafLine (frac D x y) (frac D x (base D).2)

theorem leaf_cost (x y : ↥V) : Cost f 2560 (fun w =>
    diff w (base D)≠0 ∧ via (val D w) (source D x y)=
      leafLine ((w.X x.val-w.X y.val)/diff w (base D))
        ((w.X x.val-w.X (base D).2.val)/diff w (base D))) := by
  have hneg : Cost f 1533 (fun w => val D w (-1)= -1) := by
    apply ((opposite_val D 1).both (one_fact D)).map
    intro w hw
    exact hw.1.trans (congrArg Neg.neg hw.2)
  apply (((coord_def D (base D) (base_ne D) x y).both
    (coord_def D (base D) (base_ne D) x (base D).2)).both hneg).weaken (m:=2560) (by decide) |>.map
  intro w hw
  refine ⟨hw.1.1.1,?_⟩
  funext i
  have h₁ : val D w (frac D x y)=_ := hw.1.1.2
  have h₂ : val D w (frac D x (base D).2)=_ := hw.1.2.2
  fin_cases i <;> simp [source,leafLine,via,cross_apply,hw.2,h₁,h₂]

end Turaudit.Vectors
