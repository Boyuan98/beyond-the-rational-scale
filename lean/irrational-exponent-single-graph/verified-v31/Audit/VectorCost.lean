module

public import Audit.VectorLeafLine
public import Audit.SymbolHost

/-! Coordinatewise computation of cross products and detection of zero vectors in a finite batch. The chosen map of field values is only required to respect the listed operations. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Vectors
open Finset PG Module Matrix
open scoped Classical
open Symbols Compare
variable {U Z Y : Type} {f : Compare.Labels U Z} {V : Finset U} [Fintype Y]
    (D : Data f V Y)

abbrev via {K L : Type} (φ : K → L) (x : Vec K) : Vec L := φ ∘ x

theorem sub_cost (x y : Carrier D) :
    Cost f 1021 (fun w => val D w (x-y)=val D w x-val D w y) := by
  apply (add_fact D (x-y) y).map
  intro w hw
  rw [sub_add_cancel] at hw
  exact eq_sub_of_add_eq hw.symm

theorem minor_cost (x y a b : Carrier D) : Cost f 3063 (fun w =>
    val D w (x*y-a*b)=val D w x*val D w y-val D w a*val D w b) := by
  apply ((sub_cost D (x*y) (a*b)).both ((mul_fact D x y).both (mul_fact D a b))).map
  intro w hw
  rw [hw.1,hw.2.1,hw.2.2]

theorem cross_cost (x y : Vec (Carrier D)) : Cost f 9189 (fun w =>
    via (val D w) (x ⨯₃ y)=via (val D w) x ⨯₃ via (val D w) y) := by
  apply ((minor_cost D (x 1) (y 2) (x 2) (y 1)).both
    ((minor_cost D (x 2) (y 0) (x 0) (y 2)).both
      (minor_cost D (x 0) (y 1) (x 1) (y 0)))).map
  intro w hw
  funext i
  fin_cases i
  · exact hw.1
  · exact hw.2.1
  · exact hw.2.2

theorem scalar_zero (x : Carrier D) : Cost f 2042 (fun w => val D w x=0 ↔ x=0) := by
  by_cases he : x=0
  · subst x
    exact ((zero_fact D).weaken (m:=2042) (by decide)).map fun _ hz => iff_of_true hz rfl
  exact ((ne_fact D he).both (zero_fact D)).map (fun _ h => iff_of_false
    (fun e => h.1 (e.trans h.2.symm)) he)

theorem vector_zero (x : Vec (Carrier D)) : Cost f 6126 (fun w =>
    via (val D w) x=0 ↔ x=0) := by
  have h := Cost.each (A:=fun i w => val D w (x i)=0 ↔ x i=0) (fun i => scalar_zero D (x i))
  rw [Fintype.card_fin] at h
  apply h.map
  intro w hw
  exact ⟨fun he => funext fun i => (hw i).mp (congrFun he i),
    fun he => funext fun i => (hw i).mpr (congrFun he i)⟩

theorem cross_zero (x y : Vec (Carrier D)) : Cost f 15315 (fun w =>
    via (val D w) x ⨯₃ via (val D w) y=0 ↔ x ⨯₃ y=0) := by
  apply ((cross_cost D x y).both (vector_zero D (x ⨯₃ y))).map
  intro w h
  rw [←h.1,h.2]

end Turaudit.Vectors
