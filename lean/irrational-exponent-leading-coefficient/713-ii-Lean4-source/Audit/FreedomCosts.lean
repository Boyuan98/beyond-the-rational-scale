module

public import Audit.FreedomCost

/-! Add parameter counts for a rectangle and compare with the size of an independent tuple. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Freedom
open Finset
open scoped Classical
variable {K F I J : Type} [Field K] [Field F] [Algebra F K] {x : I → K}
    {s : Finset K} {n : ℕ}

theorem range_cost (F : Type) [Field F] [Algebra F K] [Fintype I]
    (s : Finset K) (x : I → K) : Cost F s (Fintype.card I) (Set.range x) :=
  ⟨vals x,card_vals x,Set.range_subset_iff.mpr fun i =>
    mem F (mem_union_right _ (mem_vals x i))⟩

theorem Cost.upper [Fintype I] (h : Cost F s n (Set.range x)) (ha : AlgebraicIndependent F x) :
    Fintype.card I ≤ s.card+n := by
  obtain ⟨t,ht,he⟩ := h
  exact (independent_card ha (s∪t) (fun i => he ⟨i,rfl⟩)).trans
    ((card_union_le _ _).trans (Nat.add_le_add_left ht _))

theorem rectangle [Fintype I] {x : I → J → K}
    (h : ∀ i, Cost F s n (Set.range (x i))) :
    Cost F s (Fintype.card I*n) (Set.range (Function.uncurry x)) := by
  choose t ht he using h
  refine ⟨univ.biUnion t,card_biUnion_le.trans ?_,?_⟩
  · exact (sum_le_sum fun i _ => ht i).trans (by simp)
  rintro _ ⟨⟨i,j⟩,rfl⟩
  exact mono F (union_subset_union (Subset.refl _)
    (show t i ⊆ univ.biUnion t from fun _ hu => mem_biUnion.mpr ⟨i,mem_univ _,hu⟩))
    (he i ⟨j,rfl⟩)

theorem Cost.recover {X Y : Set K} (h : Cost F s n X)
    (g : ∀ t : Finset K, s ⊆ t → X ⊆ span F t → Y ⊆ span F t) :
    Cost F s n Y := by
  obtain ⟨u,hu,he⟩ := h
  exact ⟨u,hu,g _ subset_union_left he⟩

end Turaudit.Freedom
