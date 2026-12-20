module

public import Audit.FourBoth
public import Audit.HostPlace

/-! The four sides and two named points of the physical frame, using the same frame labels as the single-graph construction. -/
@[expose] public section
set_option autoImplicit false
set_option exponentiation.threshold 50000
noncomputable section
namespace Turaudit.Boards
open SimpleGraph Finset Wire
open scoped Classical
variable {W : Type*} [Fintype W] {G : SimpleGraph W} {D d q : ℕ}
variable {s : UnitScale}
variable {T : Tables s G q} {j l x y a b z : W} {i r : Bool}

abbrev Tables.book (T : Tables s G q) := T.both.table

def Tables.frame (T : Tables s G q) : Wire.Frame → W
  | .A => T.P.axis 0
  | .B => T.P.axis 1
  | .C => T.P.axis 2
  | .D => T.B.line

theorem Tables.axis_sep (T : Tables s G q) (i : Fin 3) :
    T.P.axis i ≠ T.B.line := (T.P.arm T.B.line T.B.valid i).lines.ne

theorem Tables.frame_inj (T : Tables s G q) : Function.Injective T.frame := by
  have hh := T.P.injective ⟨_,T.B.valid⟩
  have hab := hh.ne (by decide : (0:Fin 3)≠1)
  have hac := hh.ne (by decide : (0:Fin 3)≠2)
  have hbc := hh.ne (by decide : (1:Fin 3)≠2)
  intro a b he
  cases a <;> cases b <;> simp [Tables.frame,hab,hac,hbc,Ne.symm hab,Ne.symm hac,Ne.symm hbc,
    T.axis_sep,fun i => Ne.symm (T.axis_sep i)] at he ⊢

theorem Tables.frame_light (hj : j ∈ T.B.pool) (f : Wire.Frame) : light G (T.frame f) j := by
  cases f
  · exact (T.P.arm j (T.B.sub hj) 0).lines
  · exact (T.P.arm j (T.B.sub hj) 1).lines
  · exact (T.P.arm j (T.B.sub hj) 2).lines
  · exact (T.B.light hj).symm

theorem Tables.base (T : Tables s G q) :
    G.Adj T.P.v (T.frame .A) ∧ G.Adj T.P.v (T.frame .B) ∧ G.Adj T.P.v (T.frame .C) ∧
      G.Adj T.B.origin (T.frame .B) ∧ G.Adj T.B.origin (T.frame .D) ∧
      T.P.v ≠ T.B.origin ∧ ¬ G.Adj T.P.v (T.frame .D) := by
  have p := T.P.arm T.B.line T.B.valid
  exact ⟨(p 0).base,(p 1).base,(p 2).base,(p 1).mid,(p 1).tip,(p 1).points.ne,(p 1).off⟩

end Turaudit.Boards
