module

public import Audit.NeighbourMarks
public import Audit.HostCore

/-! §11.7. Both orientations of each edge are checked. Failure counts
are taken in the graph before any marks are removed. Each lost
unordered edge is charged to one or two marked oriented incidences. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Core
open SimpleGraph Finset Glue
open scoped Classical
variable {U V W : Type*} [Fintype W] (B : Block U V) (G : SimpleGraph W) (K : ℕ)

def cleared : SimpleGraph W where
  Adj j x := G.Adj j x ∧ goodEdge B G K j x ∧ goodEdge B G K x j
  symm := ⟨fun _ _ h => ⟨h.1.symm,h.2.2,h.2.1⟩⟩
  loopless := ⟨fun _ h => h.1.ne rfl⟩

theorem cleared_le : cleared B G K ≤ G := fun _ _ h => h.1

def marks := (univ : Finset (W × W)).filter fun p =>
  G.Adj p.1 p.2 ∧ ¬goodEdge B G K p.1 p.2

def incidences (G : SimpleGraph W) :=
  (univ : Finset (W × W)).filter fun p => G.Adj p.1 p.2

def failures := ∑ p ∈ incidences G, failed B G K p.1 p.2

theorem charged : G.edgeFinset ⊆ (cleared B G K).edgeFinset ∪
    (marks B G K).image (fun p => s(p.1,p.2)) := by
  intro e he
  induction e using Sym2.inductionOn with
  | _ j x =>
    have ha : G.Adj j x := by simpa using he
    by_cases h : goodEdge B G K j x
    · by_cases h' : goodEdge B G K x j
      · apply mem_union_left
        rw [mem_edgeFinset,mem_edgeSet]
        exact ⟨ha,h,h'⟩
      · exact mem_union_right _ (mem_image.mpr ⟨(x,j),
          mem_filter.mpr ⟨mem_univ _,ha.symm,h'⟩,Sym2.eq_swap⟩)
    · exact mem_union_right _ (mem_image.mpr ⟨(j,x),
        mem_filter.mpr ⟨mem_univ _,ha,h⟩,rfl⟩)

theorem edge_loss : edges G ≤ edges (cleared B G K) + (marks B G K).card := by
  apply (card_le_card (charged B G K)).trans
  exact (card_union_le _ _).trans (Nat.add_le_add_left card_image_le _)

theorem mark_budget {h : ℝ} (hh : 0 ≤ h) (hm : minimum h G) :
    ((marks B G K).card:ℝ)*h^2 ≤ 10*(failures B G K:ℝ) := by
  have hsub : marks B G K ⊆ incidences G := fun p hp =>
    mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hp).2.1⟩
  unfold failures
  rw [Nat.cast_sum, mul_sum]
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg hsub
    (fun _ _ _ => mul_nonneg (by norm_num) (Nat.cast_nonneg _)))
  rw [← nsmul_eq_mul,← sum_const]
  apply sum_le_sum
  intro p hp
  obtain ⟨ha,hbad⟩ := (mem_filter.mp hp).2
  have hd : h ≤ G.degree p.1 := hm _ (mem_active.mpr (G.mem_support.mpr ⟨_,ha⟩))
  apply le_trans (pow_le_pow_left₀ hh hd 2)
  unfold goodEdge at hbad
  exact_mod_cast (lt_of_not_ge hbad).le

end Turaudit.Core
