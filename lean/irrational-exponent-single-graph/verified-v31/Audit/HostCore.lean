module

public import Audit.Reduction

/-! Ordinary graph reductions for §11.7. We keep isolated vertices while
computing costs, then reindex the support once. All bounds use the same n. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Core
open SimpleGraph Finset
open scoped Classical

variable {V W : Type*} [Fintype V] [Fintype W] {G : SimpleGraph V} {J : SimpleGraph W}

theorem cod_copy (f : G.Copy J) (x y : V) : cod G x y ≤ cod J (f x) (f y) := by
  let g : G.commonNeighbors x y → J.commonNeighbors (f x) (f y) :=
    fun z => ⟨f z.val, (J.mem_commonNeighbors).2
      ⟨f.toHom.map_adj (G.mem_commonNeighbors.mp z.property).1,
       f.toHom.map_adj (G.mem_commonNeighbors.mp z.property).2⟩⟩
  exact Fintype.card_le_of_injective g fun _ _ h =>
    Subtype.ext (f.injective (congrArg Subtype.val h))

theorem heavy_copy (f : G.Copy J) (T : ℕ) : heavy G T ≤ heavy J T := by
  unfold heavy
  apply sum_le_sum_of_injOn f f.injective.injOn (subset_univ _)
    _ (fun _ _ _ => Nat.zero_le _)
  intro x _
  apply sum_le_sum_of_injOn f f.injective.injOn (subset_univ _)
    _ (fun _ _ _ => Nat.zero_le _)
  intro y _
  split
  · next h =>
    have hc := cod_copy f x y
    have hne : f x ≠ f y := f.injective.ne h.1
    rw [ite_eq_left (And.intro hne (h.2.trans hc))]
    exact hc
  · exact Nat.zero_le _

def active (G : SimpleGraph V) : Finset V := univ.filter fun x => x ∈ G.support

theorem mem_active {x : V} : x ∈ active G ↔ x ∈ G.support := by simp [active]

theorem active_mono {H : SimpleGraph V} (h : H ≤ G) : active H ⊆ active G :=
  fun _ hx => mem_active.mpr (support_mono h (mem_active.mp hx))

def edges (G : SimpleGraph V) := G.edgeFinset.card

def potential (h : ℝ) (G : SimpleGraph V) :=
  (edges G:ℝ) - (active G).card*h

def minimum (h : ℝ) (G : SimpleGraph V) :=
  ∀ x ∈ active G, h ≤ G.degree x

theorem shrink (x : V) (hx : x ∈ active G) :
    (active (G.deleteIncidenceSet x)).card+1 ≤ (active G).card := by
  have hs : active (G.deleteIncidenceSet x) ⊆ (active G).erase x := by
    intro y hy
    have hy' := G.support_deleteIncidenceSet_subset x (mem_active.mp hy)
    exact mem_erase.mpr ⟨hy'.2,mem_active.mpr hy'.1⟩
  exact (Nat.add_le_add_right (card_le_card hs) 1).trans_eq (card_erase_add_one hx)

theorem delete_bound (x : V) :
    edges G ≤ edges (G.deleteIncidenceSet x) + G.degree x := by
  unfold edges
  have hh : (G.deleteIncidenceSet x).edgeFinset.card = G.edgeFinset.card - G.degree x := by
    exact G.card_edgeFinset_deleteIncidenceSet x
  have h : G.edgeFinset.card ≤ (G.deleteIncidenceSet x).edgeFinset.card + G.degree x := by omega
  convert h using 3
  ext e
  simp only [mem_edgeFinset]

/-- Maximising the edge excess proves the entire iterative peel at once. -/
theorem peel (G : SimpleGraph V) {h : ℝ} (hh : 0 ≤ h) :
    ∃ H : SimpleGraph V, H ≤ G ∧ minimum h H ∧ potential h G ≤ potential h H := by
  let S := univ.filter fun H : SimpleGraph V => H ≤ G
  have hg : G ∈ S := mem_filter.mpr ⟨mem_univ _,le_rfl⟩
  obtain ⟨H,hH,hm⟩ := exists_max_image S (potential h) ⟨G,hg⟩
  have hl := (mem_filter.mp hH).2
  refine ⟨H,hl,?_,hm G hg⟩
  intro x hx
  have hc := hm (H.deleteIncidenceSet x)
    (mem_filter.mpr ⟨mem_univ _,(H.deleteIncidenceSet_le x).trans hl⟩)
  have hs : ((active (H.deleteIncidenceSet x)).card:ℝ)+1 ≤ (active H).card :=
    by exact_mod_cast shrink x hx
  have he : (edges H:ℝ) ≤ edges (H.deleteIncidenceSet x) + (H.degree x:ℝ) :=
    by exact_mod_cast delete_bound (G:=H) x
  unfold potential at hc
  linarith [mul_le_mul_of_nonneg_right hs hh]

theorem compress (G : SimpleGraph V) {h : ℝ} (hmin : minimum h G) :
    ∃ (m : ℕ) (H : SimpleGraph (Fin m)), m ≤ Fintype.card V ∧
      H ⊑ G ∧ H.edgeFinset.card = G.edgeFinset.card ∧ ∀ x, h ≤ H.degree x := by
  let m := Fintype.card G.support
  let B := G.induce G.support
  let e : G.support ≃ Fin m := Fintype.equivFin _
  let H := B.map e.toEmbedding
  let iso : B ≃g H := SimpleGraph.Iso.map e B
  have f : H.Copy B := iso.symm.toCopy
  refine ⟨m,H,Fintype.card_le_of_injective Subtype.val Subtype.val_injective,
    ⟨(SimpleGraph.Embedding.induce _).toCopy.comp f⟩,?_,?_⟩
  · have hb : B.edgeFinset.card = G.edgeFinset.card := card_edgeFinset_induce_support
    have hm : H.edgeFinset.card = B.edgeFinset.card := by
      exact card_edgeFinset_map e.toEmbedding B
    convert hm.trans hb using 2
    ext z
    simp only [mem_edgeFinset]
  · intro x
    have hd := iso.toCopy.degree_le (iso.symm x)
    have hd' : B.degree (iso.symm x) ≤ H.degree x := by
      convert hd using 1
      simp
    have h₀ := hmin (iso.symm x).val (mem_active.mpr (iso.symm x).property)
    have he : B.degree (iso.symm x) = G.degree (iso.symm x).val :=
      degree_induce_support _
    apply h₀.trans
    apply Nat.cast_le.mpr
    rw [← he]
    exact hd'.trans (le_of_eq (Cap.degree_irrel H x _ _))

end Turaudit.Core
