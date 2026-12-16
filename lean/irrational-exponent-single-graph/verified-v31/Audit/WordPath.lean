module

public import Audit.WordRead

/-! The recorded word has distinct colours. The five path indices belong to the two required frame roles, are mutually distinct and occur on the physical table. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Transport
open SimpleGraph Finset Boards Wire
open scoped Classical
variable {W : Type*} [Fintype W] {G : SimpleGraph W} {q K m : ℕ}
    {s : UnitScale} {T : Tables s G q} {i : Bool} {x y z a b : W}
variable {w : Spell W} {p r : Track W}

omit [Fintype W] in
theorem recover (p : Track W) : vertices (p 0) (p 4) (route p)=p := by
  funext j
  fin_cases j <;> rfl

theorem Reads.start (h : Reads T i w p) (b : Bool) : p (endAt b) ∈ T.V := by
  cases b
  · exact h.left
  · exact h.right

theorem Reads.distinct (h : Reads T i w p) : Function.Injective p :=
  recover p ▸ (Tables.colours h.road h.off).1

theorem Reads.rainbow (h : Reads T i w p) : Function.Injective w := by
  rw [← h.name]
  exact (Tables.colours h.road h.off).2.1

theorem Reads.tinted (h : Reads T i w p) (j : Fin 4) : w j ∈ T.indices (Boards.side i) := by
  rw [← h.name]
  exact (Tables.colours h.road h.off).2.2 j

theorem Reads.physical (h : Reads T i w p) (j : Fin 4) :
    (p (pathA j),p (pathB j),w j) ∈ T.physical.tab := by
  obtain ⟨he,hc⟩ := h.cell j
  rw [← hc]
  exact Tables.seen he

def axisFor (j : Fin 5) : Wire.Frame := if j.val%2=0 then .B else .A

theorem Reads.slot (h : Reads T i w p) (j : Fin 5) : p j ∈ T.indices (axisFor j) := by
  have hr := Latin.road.mp h.road
  fin_cases j
  · exact (Tables.roles hr.start).2.1
  · exact (Tables.roles hr.start).1
  · exact (Tables.roles hr.first).2.1
  · exact (Tables.roles hr.last).1
  · exact (Tables.roles hr.stop).2.1

theorem Reads.avoids (h : Reads T i w p) (j : Fin 5) (t : Fin 4) : p j≠w t := by
  apply Tables.separate (h.slot j) (h.tinted t)
  cases i <;> fin_cases j <;> decide

end Turaudit.Transport
