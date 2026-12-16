module

public import Audit.CubicTuples

/-! Sampling three right vertices with replacement and deleting a first coordinate of each surviving bad triple. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Pairs
open Finset SimpleGraph Cubic Glue
open scoped Classical
variable {X Y : Type*} (S : Finset X) (Q : Finset Y) (R : X → Y → Prop)
    (P : Tri X → Prop)

def accepts (u : Tri Y) (x : X) := R x u.1 ∧ R x u.2.1 ∧ R x u.2.2
def right (p : Tri X) (y : Y) := R p.1 y ∧ R p.2.1 y ∧ R p.2.2 y
def common (u : Tri Y) := S.filter (accepts R u)
def fails := (full S).filter (fun p => ¬ P p)
def trim (u : Tri Y) := common S R u \ (fails (common S R u) P).image Prod.fst
def count := ∑ x ∈ S, (Q.filter (R x)).card

theorem trim_good (u : Tri Y) (p : Tri X) (hp : p ∈ full (trim S R P u)) : P p := by
  obtain ⟨ha,hb,hc⟩ := (in_full _).mp hp
  by_contra hf
  exact (mem_sdiff.mp ha).2 (mem_image.mpr ⟨p,mem_filter.mpr
    ⟨(in_full _).mpr ⟨sdiff_subset ha,sdiff_subset hb,sdiff_subset hc⟩,hf⟩,rfl⟩)

theorem trim_le (u : Tri Y) :
    (common S R u).card ≤ (trim S R P u).card + (fails (common S R u) P).card := by
  have hh := le_card_sdiff ((fails (common S R u) P).image Prod.fst) (common S R u)
  have he := card_image_le (s:=fails (common S R u) P) (f:=Prod.fst)
  unfold trim
  omega

theorem sum_common :
    (∑ u ∈ full Q,(common S R u).card) = ∑ x ∈ S,(Q.filter (R x)).card^3 := by
  unfold common
  rw [Count.exchange (full Q) S (fun x u => accepts R u x)]
  apply sum_congr rfl
  intro x _
  rw [← full_card]
  congr 1
  ext u
  rw [mem_filter]
  simp only [mem_filter,in_full,accepts]
  tauto

theorem survivors (u : Tri Y) :
    fails (common S R u) P = (fails S P).filter (fun p => accepts R u p.1 ∧
      accepts R u p.2.1 ∧ accepts R u p.2.2) := by
  ext p
  simp only [fails,mem_filter,common,in_full]
  tauto

theorem sum_fails :
    (∑ u ∈ full Q, (fails (common S R u) P).card) =
      ∑ p ∈ fails S P, (Q.filter (right R p)).card^3 := by
  simp_rw [survivors]
  rw [Count.exchange (full Q) (fails S P) (fun p u =>
    accepts R u p.1 ∧ accepts R u p.2.1 ∧ accepts R u p.2.2)]
  apply sum_congr rfl
  intro p _
  rw [← full_card]
  congr 1
  ext u
  rw [mem_filter]
  simp only [mem_filter,in_full,accepts,right]
  tauto

end Turaudit.Pairs
