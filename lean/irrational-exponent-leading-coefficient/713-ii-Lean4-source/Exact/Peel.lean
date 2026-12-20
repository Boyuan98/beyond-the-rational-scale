module

public import Exact.Mix
public import Audit.ToClean

/-! A weighted peel protects all retained degrees on a chosen shore. Reindexing support preserves each of these degrees. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Exact
open SimpleGraph Finset Core
open scoped Classical

namespace Trim
variable {V : Type} [Fintype V] {J G : SimpleGraph V} {h : ℝ}

def value (h : ℝ) (c : V → ℝ) (G : SimpleGraph V) :=
  potential h G - ∑ x ∈ active G, c x

theorem peel (G : SimpleGraph V) (hh : 0≤h) {c : V → ℝ} (hc : ∀ x, 0≤c x) :
    ∃ H : SimpleGraph V, H ≤ G ∧ (∀ x∈active H, h+c x ≤ H.degree x) ∧
      value h c G ≤ value h c H := by
  let S := univ.filter fun H : SimpleGraph V => H ≤ G
  have hg : G ∈ S := mem_filter.mpr ⟨mem_univ _,le_rfl⟩
  obtain ⟨H,hH,hm⟩ := exists_max_image S (value h c) ⟨G,hg⟩
  have hl := (mem_filter.mp hH).2
  refine ⟨H,hl,?_,hm G hg⟩
  intro x hx
  have hd := hm (H.deleteIncidenceSet x)
    (mem_filter.mpr ⟨mem_univ _,(H.deleteIncidenceSet_le x).trans hl⟩)
  have hs : ((active (H.deleteIncidenceSet x)).card:ℝ)+1 ≤ (active H).card :=
    by exact_mod_cast shrink x hx
  have he : (edges H:ℝ) ≤ edges (H.deleteIncidenceSet x) + (H.degree x:ℝ) :=
    by exact_mod_cast delete_bound (G:=H) x
  have hu : active (H.deleteIncidenceSet x) ⊆ (active H).erase x := by
    intro y hy
    have hy' := H.support_deleteIncidenceSet_subset x (mem_active.mp hy)
    exact mem_erase.mpr ⟨hy'.2,mem_active.mpr hy'.1⟩
  have h' : ∑ y∈active (H.deleteIncidenceSet x), c y ≤ ∑ y∈(active H).erase x,c y :=
    sum_le_sum_of_subset_of_nonneg hu (fun y _ _ => hc y)
  unfold value potential at hd
  linarith [mul_le_mul_of_nonneg_right hs hh,sum_erase_add _ c hx]

theorem compress (G : SimpleGraph V) :
    ∃ (m : ℕ) (H : SimpleGraph (Fin m)) (g : H.Copy G), m ≤ Fintype.card V ∧
      H.edgeFinset.card = edges G ∧ ∀ x, g x ∈ active G ∧ H.degree x = G.degree (g x) := by
  let m := Fintype.card G.support
  let B := G.induce G.support
  let e : G.support ≃ Fin m := Fintype.equivFin _
  let H := B.map e.toEmbedding
  let iso : B ≃g H := SimpleGraph.Iso.map e B
  let f : H.Copy B := iso.symm.toCopy
  let g := (SimpleGraph.Embedding.induce _).toCopy.comp f
  refine ⟨m,H,g,Fintype.card_le_of_injective Subtype.val Subtype.val_injective,?_,?_⟩
  · have hb : B.edgeFinset.card = G.edgeFinset.card := card_edgeFinset_induce_support
    have hm : H.edgeFinset.card = B.edgeFinset.card := by exact card_edgeFinset_map e.toEmbedding B
    unfold edges
    convert hm.trans hb using 2
    ext z
    simp only [mem_edgeFinset]
  intro x
  refine ⟨mem_active.mpr (iso.symm x).property,le_antisymm ((le_of_eq (Cap.degree_irrel H x _ _)).trans (g.degree_le x)) ?_⟩
  have hd := iso.toCopy.degree_le (iso.symm x)
  have hd' : B.degree (iso.symm x) ≤ H.degree x := by
    convert hd using 1
    simp
  have he : B.degree (iso.symm x) = G.degree (iso.symm x).val := degree_induce_support _
  rw [he] at hd'
  exact hd'.trans (le_of_eq (Cap.degree_irrel H x _ _))

end Trim
end Turaudit.Exact
