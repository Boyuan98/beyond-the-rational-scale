module

public import Audit.WordLocal

/-! Check all three parts of Wire.ready with the same physical table. The auxiliary edges, their four observations and all 6991 internal positions are accounted for. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Transport
open SimpleGraph Finset Boards Wire Selector
open scoped Classical
variable {W : Type*} [Fintype W] {G : SimpleGraph W} {q K m : ℕ}
    {s : UnitScale} {T : Tables s G q} {i : Bool} {x y z a b : W}
variable {w : Spell W} {p r : Track W}
variable {e f : Arrow W} {S R : Finset (Arrow W)}
variable {N b₀ ρ : ℝ}
variable {F : Arrow W → Finset W} {c : W → Fin 3}
variable {E : Time → Arrow W}
variable {A X J P L : Type*} {n : ℕ} (D : Specs n A X) (t : Forest X J P L)
    (k : Stable n A X J → W) (u : Use n A X)

theorem Circuit.frames (h : Circuit S E) (hf : Family T i w S) (a : Piece) (f : Frame)
    (ht : takes D (part (E:=J) u a) f) : G.Adj (fill E a) (T.physical.fr f) := by
  rcases a with ⟨j,b⟩|⟨j,r⟩
  · have hh := (hf _ (h.mem (innerTime j))).slot (parity (innerTime j)) b
    have he : sourceSide (parity (innerTime j))=f := by
      simp only [takes,part,mainFrame,reduceCtorEq,false_and,or_false] at ht
      rw [← ht]
      by_cases hp : (j.val+1)%2=0 <;> simp [sourceSide,parity,innerTime,hp]
    rw [he] at hh
    exact Tables.on_frame hh
  · have hh := (hf _ (h.mem j.castSucc)).read.slot r
    have he : axisFor r=f := by simpa [takes,part,mainFrame,axisFor] using ht
    rw [he] at hh
    exact Tables.on_frame hh

theorem Circuit.coordinates (h : Circuit S E) (hf : Family T i w S) (j : Step) (b : Bool) :
    map3 (mapAt D k u E) (triple D t (.coord u j b)) ∈ T.physical.tab := by
  change (mapAt D k u E (left D u j b),(E j.castSucc).path (endAt b),
    mapAt D k u E (direction D u j b)) ∈ T.physical.tab
  rw [(h.endpoints D k u j b).1,(h.endpoints D k u j b).2]
  exact (hf _ (h.mem j.castSucc)).record b

theorem Circuit.steps (h : Circuit S E) (hf : Family T i w S)
    (hw : ∀ j, k (.colour (word u) j)=w j) (j : Step) (r : Fin 4) :
    map3 (mapAt D k u E) (triple D t (.step u j r)) ∈ T.physical.tab := by
  change ((E j.castSucc).path (pathA r),(E j.castSucc).path (pathB r),
    k (.colour (word u) r)) ∈ T.physical.tab
  rw [hw]
  exact (hf _ (h.mem j.castSucc)).read.physical r

theorem Repair.ready {a : Bool → Node W} {g : Piece → W}
    (h : Repair T i w a g) (hw : ∀ j, k (.colour (word u) j)=w j) :
    Wire.ready D t T.physical k u (coord a false) (coord a true) g := by
  obtain ⟨S,E,hE,hf,rfl,rfl⟩ := h
  exact ⟨hE.frames D u hf,hE.coordinates D t k u hf,hE.steps D t k u hf hw⟩

theorem valid_of_unblocked (h : ¬Blocked T i w K e) (hw : ∀ j, k (.colour (word u) j)=w j) :
    Sample.valid K (Wire.ready D t T.physical k u (coord e.state false) (coord e.state true)) := by
  intro R hr
  have ht : Sample.valid K (Repair T i w e.state) := of_not_not h
  obtain ⟨g,hg,hi,ha⟩ := ht R hr
  exact ⟨g,hg.ready D t k u hw,hi,ha⟩

end Turaudit.Transport
