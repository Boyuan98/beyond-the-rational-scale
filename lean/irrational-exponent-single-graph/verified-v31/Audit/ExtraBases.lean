module

public import Audit.ChooseThree

/-! Avoid the blocking set and all three point positions at the
same time. This argument does not need a global bipartition. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Low
open Finset Pairing SimpleGraph
open scoped Classical
variable {W : Type*} [Fintype W] {G : SimpleGraph W}
    {n K k q : ℕ} {hn : R0.Legal n} {e : Move W}

def baseList (G : SimpleGraph W) (k : ℕ) (e : Move W) (B : Finset W) (a : Option Bool) :=
  G.neighborFinset (point e a) \
    (excluded G k e.w (point e a) ∪ B ∪ univ.image (point e))

theorem list_large {B : Finset W} (hc : B.card ≤ K) (hk : K+5 ≤ q)
    (hmin : Core.minimum ((3*q:ℕ):ℝ) G) (hs : star G e)
    (ha : ∀ a, (e.w,point e a) ∉ crowded G k q) (a : Option Bool) :
    q+2 ≤ (baseList G k e B a).card := by
  have hex := few_excluded G k (hs a) (ha a)
  have hi : (univ.image (point e)).card ≤ 3 := card_image_le.trans (by simp)
  have hd : 3*q ≤ (G.neighborFinset (point e a)).card := by
    rw [G.card_neighborFinset_eq_degree]
    exact_mod_cast hmin _ (Core.mem_active.mpr (G.mem_support.mpr ⟨_,(hs a).symm⟩))
  let E := excluded G k e.w (point e a)
  let L := E ∪ B ∪ univ.image (point e)
  have hl : L.card ≤ q+K+3 :=
    (card_union_le _ _).trans (Nat.add_le_add ((card_union_le _ _).trans (Nat.add_le_add hex hc)) hi)
  have hsub : G.neighborFinset (point e a) ⊆ baseList G k e B a ∪ L := by
    intro x hx
    by_cases hx' : x ∈ L
    · exact mem_union_right _ hx'
    · exact mem_union_left _ (mem_sdiff.mpr ⟨hx,hx'⟩)
  have hu := (card_le_card hsub).trans (card_union_le _ _)
  omega

theorem list_ok {B : Finset W} {a : Option Bool} {y : W}
    (hs : star G e) (hy : y ∈ baseList G k e B a) :
    point e a ∈ few G k e.w y ∧ y ≠ e.w ∧ y ∉ B ∧ ∀ b, point e b ≠ y := by
  obtain ⟨he,hout⟩ := mem_sdiff.mp hy
  have h : ¬broad G k e.w y := fun h =>
    hout (mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨he,h⟩)))
  refine ⟨(few_mem _ _).mpr ⟨hs a,((G.mem_neighborFinset _ _).mp he).symm,
      (lt_of_not_ge (fun t => h (.inr t))).le⟩,fun t => h (.inl t.symm),
    fun t => hout (mem_union_left _ (mem_union_right _ t)),?_⟩
  intro b hb
  exact hout (mem_union_right _ (mem_image.mpr ⟨b,mem_univ _,hb⟩))

theorem base_count (hmin : Core.minimum ((3*q:ℕ):ℝ) G) (hk : K+5 ≤ q)
    (he : e ∈ remainder (Glue.small hn) G K k q) :
    q^3 ≤ (univ.filter fun A => Blocked hn G K k A e).card := by
  obtain ⟨hl,hp,hf⟩ := mem_filter.mp he
  obtain ⟨hs,hb⟩ := (in_losses _ _ _).mp hl
  obtain ⟨B,hB⟩ := not_available.mp hb
  apply choose_bases (list_large hB.size hk hmin hs hf)
  intro A hA ha
  have h a := list_ok hs (ha a)
  refine mem_filter.mpr ⟨mem_univ _,⟨⟨fun a => (h a).1,?_⟩,?_,B,hB,fun a => (h a).2.2.1⟩⟩
  · intro a b hab
    exact (few_mem _ _).mpr ⟨(hs a).symm,(hs b).symm,
      (lt_of_not_ge (fun t => hp _ _ hab (.inr t))).le⟩
  · apply Wire.sum_inj
    · intro a b ht
      exact Classical.byContradiction (fun hab => hp _ _ hab (.inl ht))
    · rintro (_|a) (_|b) ht
      · rfl
      · exact False.elim ((h b).2.1 ht.symm)
      · exact False.elim ((h a).2.1 ht)
      · exact congrArg some (hA ht)
    · rintro a (_|b)
      · exact (hs a).ne.symm
      · exact (h b).2.2.2 a

end Turaudit.Low
