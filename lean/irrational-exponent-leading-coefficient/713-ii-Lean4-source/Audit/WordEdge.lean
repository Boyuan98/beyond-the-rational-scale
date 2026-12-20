module

public import Audit.WordLoads
public import Audit.DartLoop
public import Audit.TwoCuts
public import Audit.FiniteColours

/-! The auxiliary edge of §8.2. States are ordered pairs on the first or third frame line. The edge label consists precisely of the five reading indices. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Transport
open SimpleGraph Finset Boards Wire
open scoped Classical
abbrev Node (W : Type*) := Bool → W

structure Arrow (W : Type*) where
  path : Track W
  state : Bool → Node W
  deriving Fintype

variable {W : Type*} [Fintype W] {G : SimpleGraph W} {q K m : ℕ}
    {s : UnitScale} {T : Tables s G q} {i : Bool} {x y z a b : W}
variable {w : Spell W} {p r : Track W}
variable {e f : Arrow W}

def tag (a : Node W) := univ.image a
def label (e : Arrow W) := univ.image e.path
def ends (e : Arrow W) := tag (e.state false) ∪ tag (e.state true)

omit [Fintype W] in
theorem tag_mem {a : Node W} : z ∈ tag a ↔ ∃ b, a b=z := by simp only [tag,mem_image,mem_univ,true_and]
omit [Fintype W] in
theorem label_mem : z ∈ label e ↔ ∃ j, e.path j=z := by simp [label]
omit [Fintype W] in
theorem ends_mem : z ∈ ends e ↔ ∃ i b, e.state i b=z := by
  simp only [ends,mem_union,tag_mem,Bool.exists_bool]

omit [Fintype W] in
theorem tag_size (a : Node W) : (tag a).card ≤ 2 :=
  card_image_le.trans (by simp)

omit [Fintype W] in
theorem label_size (e : Arrow W) : (label e).card ≤ 5 :=
  card_image_le.trans (by simp)

omit [Fintype W] in
theorem ends_size (e : Arrow W) : (ends e).card ≤ 4 :=
  (card_union_le _ _).trans (Nat.add_le_add (tag_size _) (tag_size _))

structure Fits (T : Tables s G q) (i : Bool) (w : Spell W) (e : Arrow W) : Prop where
  read : Reads T i w e.path
  step : ∀ b, (T.book false).edge (e.path (endAt b)) (e.state false b)
  value : ∀ b, (T.book false).ink (e.path (endAt b)) (e.state false b)=e.state true b

structure Clear (e : Arrow W) : Prop where
  apart : ∀ i, Function.Injective (e.state i)
  clear : Disjoint (ends e) (label e)

def sourceSide (b : Bool) : Wire.Frame := if b then .C else .A

theorem Fits.slot (h : Fits T i w e) (j b : Bool) :
    e.state j b ∈ T.indices (sourceSide j) := by
  have hr := Tables.roles (h.step b)
  cases j
  · exact hr.1
  rw [← h.value]
  exact hr.2.2

theorem Fits.adjacent (h : Fits T i w e) :
    Disjoint (tag (e.state false)) (tag (e.state true)) := by
  rw [Finset.disjoint_left]
  intro z hz hs
  obtain ⟨b,rfl⟩ := tag_mem.mp hz
  obtain ⟨a,ha⟩ := tag_mem.mp hs
  exact Tables.separate (h.slot true a) (h.slot false b) (by decide) ha

theorem Fits.record (h : Fits T i w e) (b : Bool) :
    (e.state false b,e.path (endAt b),e.state true b) ∈ T.physical.tab := by
  rw [← h.value]
  exact Tables.seen (h.step b)

end Turaudit.Transport
