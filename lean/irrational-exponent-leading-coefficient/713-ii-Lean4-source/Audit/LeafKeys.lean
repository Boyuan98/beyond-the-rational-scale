module

public import Audit.LeafCells

/-! Distinctness for anchored leaves. Only a main observation determines the whole leaf. Different leaves can share a companion before one chooses a fresh subfamily. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.LeafSupply
open SimpleGraph Finset Transport Boards Real Filter
open scoped Classical
variable {W : Type*} [Fintype W] {G : SimpleGraph W} {q K : ℕ} {s : UnitScale}
    {T : Tables s G q} {N h b₀ : ℝ} {A B P L F : Finset W} {x y z a b j : W}
variable {u v : Cell W} {e f : Leaf W} {J I : Finset (Leaf W)}

theorem main_cell (he : e∈leaves T A a) : e.1∈cells T A := (leaf_iff.mp he).1.1.1
theorem mate_cell (he : e∈leaves T A a) : e.2∈cells T A := (leaf_iff.mp he).1.1.2
theorem equal_colour (he : e∈leaves T A a) : colour T e=ink T e.2 := (leaf_iff.mp he).1.2.1
theorem fixed (he : e∈leaves T A a) : anchor e=a := (leaf_iff.mp he).2
theorem in_first (he : e∈leaves T A a) : first e∈T.indices .A :=
  (Tables.roles (cell_iff.mp (main_cell he)).2).1
theorem in_right (he : e∈leaves T A a) : right e∈A := (cell_iff.mp (main_cell he)).1
theorem in_mate (he : e∈leaves T A a) : mate e∈A := (cell_iff.mp (mate_cell he)).1
theorem in_colour (he : e∈leaves T A a) : colour T e∈T.indices .C :=
  (Tables.roles (cell_iff.mp (main_cell he)).2).2.2

theorem first_ne (he : e∈leaves T A a) : first e≠a := by
  intro hx
  have heq := hx.trans (fixed he).symm
  have hc := (cell_iff.mp (main_cell he)).2
  have hu := (cell_iff.mp (mate_cell he)).2
  have hv := (leaf_iff.mp he).1.2.1
  unfold ink at hv
  change e.1.2=e.2.2 at heq
  rw [heq] at hc hv
  exact (leaf_iff.mp he).1.2.2 (Prod.ext ((T.book false).col hc hu hv) heq)

theorem right_ne (he : e∈leaves T A a) : right e≠mate e := by
  intro hx
  have hc := (cell_iff.mp (main_cell he)).2
  have hu := (cell_iff.mp (mate_cell he)).2
  have hv := (leaf_iff.mp he).1.2.1
  unfold ink at hv
  change e.1.1=e.2.1 at hx
  rw [hx] at hc hv
  exact (leaf_iff.mp he).1.2.2 (Prod.ext hx ((T.book false).row hc hu hv))

theorem by_colour (he : e∈leaves T A a) (hf : f∈leaves T A a)
    (hc : colour T e=colour T f) : e.2=f.2 := by
  have hu := (cell_iff.mp (mate_cell he)).2
  have hv := (cell_iff.mp (mate_cell hf)).2
  have hx : e.2.2=f.2.2 := (fixed he).trans (fixed hf).symm
  have hi := (equal_colour he).symm.trans (hc.trans (equal_colour hf))
  unfold ink at hi
  rw [hx] at hu hi
  exact Prod.ext ((T.book false).col hu hv hi) hx

theorem by_main (he : e∈leaves T A a) (hf : f∈leaves T A a) (hc : main T e=main T f) : e=f := by
  have ht := key (main_cell he) (main_cell hf) hc
  exact Prod.ext ht (by_colour he hf (congrArg (ink T) ht))

theorem main_extra (he : e∈leaves T A a) (hf : f∈leaves T A a) : main T e≠extra T f := by
  intro hh
  have ht := key (main_cell he) (mate_cell hf) hh
  exact first_ne he ((congrArg Prod.snd ht).trans (fixed hf))

end Turaudit.LeafSupply
