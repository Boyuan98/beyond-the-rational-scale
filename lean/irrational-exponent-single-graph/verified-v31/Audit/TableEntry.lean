module

public import Audit.TableFrame

/-! An observation is a triple of actual point vertices. The map to its line is globally single-valued and injective on both tables together. -/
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

def Tables.entry (T : Tables s G q) (i : Bool) (j : W) : Wire.Triple W :=
  (T.P.left j,T.P.right j,T.B.colour i j)

def Tables.used (T : Tables s G q) (w : Wire.Triple W) (j : W) :=
  ∃ i, j ∈ T.both.lines i ∧ T.entry i j=w

def Tables.observed (T : Tables s G q) : Set (Wire.Triple W) := {w | ∃ j, T.used w j}

def Tables.line (T : Tables s G q) (w : Wire.Triple W) :=
  if h : ∃ j, T.used w j then Classical.choose h else T.B.line

variable {w w' : Wire.Triple W}

theorem Tables.line_used (h : w ∈ T.observed) : T.used w (T.line w) := by
  change ∃ j, T.used w j at h
  rw [Tables.line,dite_eq_left h]
  exact Classical.choose_spec h

theorem Tables.used_pool (h : T.used w j) : j ∈ T.B.pool := by
  obtain ⟨i,hj,_⟩ := h
  exact T.both.sub i hj

theorem Tables.line_eq (h : T.used w j) : T.line w=j := by
  have hh := Tables.line_used (show w ∈ T.observed from ⟨j,h⟩)
  apply T.P.key (T.B.sub (Tables.used_pool hh)) (T.B.sub (Tables.used_pool h))
  · obtain ⟨_,_,hr⟩ := hh
    obtain ⟨_,_,ht⟩ := h
    exact congrArg (fun p : Wire.Triple W => p.1) (hr.trans ht.symm)
  · obtain ⟨_,_,hr⟩ := hh
    obtain ⟨_,_,ht⟩ := h
    exact congrArg (fun p : Wire.Triple W => p.2.1) (hr.trans ht.symm)

theorem Tables.functional (h : T.used w j) (h' : T.used w' j) : w=w' := by
  obtain ⟨i,hi,rfl⟩ := h
  obtain ⟨k,hk,rfl⟩ := h'
  cases i <;> cases k
  · rfl
  · exact False.elim (Finset.disjoint_left.mp T.both.disj hi hk)
  · exact False.elim (Finset.disjoint_left.mp T.both.disj hk hi)
  · rfl

theorem Tables.incident (h : T.used w j) (hz : Wire.member z w) : G.Adj z j := by
  obtain ⟨i,hj,rfl⟩ := h
  have hp := T.both.sub i hj
  have hy := T.B.sub hp
  rcases hz with rfl|rfl|rfl
  · exact T.P.on_line hy 0
  · exact T.P.on_line hy 1
  cases i
  · exact T.P.on_line hy 2
  · exact T.B.marked hp

def Tables.physical (T : Tables s G q) : Wire.Table G.Adj where
  fr := T.frame
  tab := T.observed
  line := T.line
  fr_inj := T.frame_inj
  other := fun _ h f => (Tables.frame_light (Tables.used_pool (Tables.line_used h)) f).ne
  inj := by
    intro u hu v hv e
    exact Tables.functional (Tables.line_used hu) (e.symm ▸ Tables.line_used hv)
  witness := fun _ h _ hz => Tables.incident (Tables.line_used h) hz

end Turaudit.Boards
