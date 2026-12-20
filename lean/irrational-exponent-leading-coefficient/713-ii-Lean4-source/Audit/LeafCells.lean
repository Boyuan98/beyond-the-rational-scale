module

public import Audit.PlantHost

/-! The ordered pairs of different first-table observations with equal colour. The right indices may lie in any chosen subset A of the retained indices. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.LeafSupply
open SimpleGraph Finset Transport Boards Real Filter
open scoped Classical
open FinCount Pairing
abbrev Cell (W : Type*) := W × W
abbrev Leaf (W : Type*) := Cell W × Cell W

variable {W : Type*} [Fintype W] {G : SimpleGraph W} {q K : ℕ} {s : UnitScale}
    {T : Tables s G q} {N h b₀ : ℝ} {A B P L F : Finset W} {x y z a b j : W}
variable {u v : Cell W} {e f : Leaf W} {J I : Finset (Leaf W)}

def cells (T : Tables s G q) (A : Finset W) := choices A (T.book false).support
def ink (T : Tables s G q) (u : Cell W) := (T.book false).ink u.1 u.2
def triple (T : Tables s G q) (u : Cell W) := (u.2,u.1,ink T u)
def line (T : Tables s G q) (u : Cell W) := T.physical.line (triple T u)
def couples (T : Tables s G q) (A : Finset W) :=
  (twins (cells T A) (ink T)).filter fun e => e.1≠e.2

def first (e : Leaf W) := e.1.2
def right (e : Leaf W) := e.1.1
def mate (e : Leaf W) := e.2.1
def colour (T : Tables s G q) (e : Leaf W) := ink T e.1
def main (T : Tables s G q) (e : Leaf W) := line T e.1
def extra (T : Tables s G q) (e : Leaf W) := line T e.2
def anchor (e : Leaf W) := e.2.2
def leaves (T : Tables s G q) (A : Finset W) (a : W) := slice (couples T A) anchor a

theorem cell_iff : u ∈ cells T A ↔ u.1∈A ∧ (T.book false).edge u.1 u.2 := by
  rcases u with ⟨x,a⟩
  rw [cells,mem_choices,Latin.mem]

theorem in_tab (hu : u∈cells T A) : triple T u ∈ T.physical.tab :=
  Tables.seen (cell_iff.mp hu).2

theorem in_pool (hu : u∈cells T A) : line T u ∈ T.B.pool :=
  Tables.used_pool (Tables.line_used (in_tab hu))

theorem key (hu : u∈cells T A) (hv : v∈cells T A) (he : line T u=line T v) : u=v := by
  have h := T.physical.inj (in_tab hu) (in_tab hv) he
  exact Prod.ext (congrArg (fun z => z.2.1) h) (congrArg Prod.fst h)

theorem couple_iff : e ∈ couples T A ↔
    (e.1 ∈ cells T A ∧ e.2 ∈ cells T A) ∧ ink T e.1=ink T e.2 ∧ e.1≠e.2 := by
  rcases e with ⟨u,v⟩
  simp only [couples,mem_filter,twins_mem,and_assoc]

theorem leaf_iff : e ∈ leaves T A a ↔
    ((e.1∈cells T A ∧ e.2∈cells T A) ∧ ink T e.1=ink T e.2 ∧ e.1≠e.2) ∧ anchor e=a := by
  rw [leaves,FinCount.mem,couple_iff]

end Turaudit.LeafSupply
