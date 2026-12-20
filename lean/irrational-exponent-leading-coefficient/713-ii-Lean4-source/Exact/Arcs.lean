module

public import Exact.Mix

/-! Ordinary oriented edge counts and sums of degrees. Empty sets are permitted throughout. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Exact
open SimpleGraph Finset LeafSupply Pairing Core Transport
open scoped Classical

variable {W : Type} [Fintype W] {G H : SimpleGraph W} {S T X Y Z : Finset W} {x y : W}
def vol (G : SimpleGraph W) (S : Finset W) := ∑ x∈S,(G.degree x:ℝ)
def ends (G : SimpleGraph W) (S T : Finset W) := choices S (near G T)

omit [Fintype W] in
theorem mem_ends : (x,y)∈ends G S T ↔ x∈S ∧ y∈T ∧ G.Adj x y := by
  rw [ends,mem_choices,near_iff]

omit [Fintype W] in
theorem arcs_symm (G : SimpleGraph W) (S T : Finset W) : arcs G S T=arcs G T S :=
  congrArg Nat.cast ((to_other G S T).antisymm (to_other G T S))

omit [Fintype W] in
theorem arcs_nonneg (G : SimpleGraph W) (S T : Finset W) : 0≤arcs G S T :=
  Nat.cast_nonneg _
theorem vol_nonneg (G : SimpleGraph W) (S : Finset W) : 0≤vol G S :=
  sum_nonneg fun _ _ => Nat.cast_nonneg _

omit [Fintype W] in
theorem arcs_le (hg : G≤H) (hs : S⊆X) (ht : T⊆Y) : arcs G S T ≤ arcs H X Y := by
  apply Nat.cast_le.mpr
  apply card_le_card
  rintro ⟨x,y⟩ h
  obtain ⟨hx,hy,ha⟩ := mem_ends.mp h
  exact mem_ends.mpr ⟨hs hx,ht hy,hg ha⟩

theorem vol_le (hg : G≤H) (hs : S⊆X) : vol G S ≤ vol H X :=
  (sum_le_sum (s:=S) (fun x _ => Nat.cast_le (α:=ℝ) |>.mpr (degree_le_of_le (v:=x) hg))).trans
    (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => Nat.cast_nonneg _))

theorem near_all (G : SimpleGraph W) (x : W) : (near G univ x).card=G.degree x := by
  rw [←card_neighborFinset_eq_degree]
  apply congrArg Finset.card
  ext y
  simp only [near_iff,mem_neighborFinset,mem_univ,true_and]

theorem all_arcs (G : SimpleGraph W) (S : Finset W) : arcs G S univ=vol G S := by
  simp only [arcs,choice_sum,near_all,vol]

theorem twice_edges (G : SimpleGraph W) : vol G univ=2*(edges G:ℝ) := by
  unfold vol edges
  exact_mod_cast G.sum_degrees_eq_twice_card_edges

omit [Fintype W] in
theorem arcs_partition (G : SimpleGraph W) (T : Finset W) (hs : Y⊆X) :
    arcs G X T=arcs G Y T+arcs G (X \ Y) T := by
  rw [arcs,arcs,arcs,choice_sum,choice_sum,choice_sum,add_comm,sum_sdiff hs]

theorem vol_partition (G : SimpleGraph W) (hs : Y⊆X) :
    vol G X=vol G Y+vol G (X \ Y) := by
  rw [←all_arcs,←all_arcs,←all_arcs,arcs_partition _ _ hs]

theorem arcs_left (G : SimpleGraph W) (S : Finset W) :
    vol G S=arcs G S S+arcs G S (univ \ S) := by
  rw [←all_arcs,arcs_symm G S univ,arcs_partition G S (subset_univ S),arcs_symm G (univ \ S)]

theorem cut_count (G : SimpleGraph W) (h : Disjoint S T) :
    (edges (G.between S T):ℝ)=arcs G S T := by
  let H := G.between S T
  have hb : H.IsBipartiteWith S T := between_isBipartiteWith (disjoint_coe.mpr h)
  have he (U : SimpleGraph W) (hu : U.IsBipartiteWith S T) : vol U S = (edges U:ℝ) := by
    unfold vol edges
    exact_mod_cast isBipartiteWith_sum_degrees_eq_card_edges hu
  change (edges H:ℝ)=_
  rw [←he H hb,vol,arcs,choice_sum]
  apply sum_congr rfl
  intro x hx
  rw [←near_all]
  congr 2
  ext y
  simp only [near_iff,mem_univ,true_and]
  change G.Adj x y ∧ (x∈S ∧ y∈T ∨ x∈T ∧ y∈S) ↔ y∈T ∧ G.Adj x y
  have hx' := disjoint_left.mp h hx
  tauto

end Turaudit.Exact
