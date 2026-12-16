module

public import Audit.FreedomAmbient

/-! A parameter bound records a finite set of additional generators over the indicated common data. All elements algebraic over those generators are allowed at no further cost. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Freedom
open Finset
open scoped Classical
variable {K F : Type} [Field K] [Field F] [Algebra F K]

abbrev span (F : Type) [Field F] [Algebra F K] (s : Finset K) :=
  cl F (s : Set K)

def Cost (F : Type) [Field F] [Algebra F K] (s : Finset K) (n : ℕ) (X : Set K) :=
  ∃ t : Finset K, t.card≤n ∧ X ⊆ span F (s∪t)

variable {s t : Finset K} {n m : ℕ} {X Y : Set K}

theorem mem (F : Type) [Field F] [Algebra F K] {x : K} (hx : x∈s) : x∈span F s :=
  contained F (s : Set K) hx

theorem mono (F : Type) [Field F] [Algebra F K] (h : s⊆t) : span F s≤span F t := cl_mono h

theorem Cost.free (h : X ⊆ span F s) : Cost F s 0 X :=
  ⟨∅,by simp,by simpa using h⟩

theorem Cost.more (h : Cost F s n X) (hle : n≤m) : Cost F s m X := by
  obtain ⟨t,ht,he⟩ := h
  exact ⟨t,ht.trans hle,he⟩

theorem Cost.restrict (h : Cost F s n X) (hle : Y⊆X) : Cost F s n Y := by
  obtain ⟨t,ht,he⟩ := h
  exact ⟨t,ht,hle.trans he⟩

theorem Cost.enlarge (h : Cost F s n X) (hs : s⊆t) : Cost F t n X := by
  obtain ⟨u,hu,he⟩ := h
  exact ⟨u,hu,fun _ hx => mono F (union_subset_union hs (Subset.refl u)) (he hx)⟩

theorem Cost.join (h : Cost F s n X) (g : Cost F s m Y) : Cost F s (n+m) (X∪Y) := by
  obtain ⟨u,hu,he⟩ := h
  obtain ⟨v,hv,hf⟩ := g
  refine ⟨u∪v,(card_union_le _ _).trans (Nat.add_le_add hu hv),?_⟩
  rintro x (hx|hy)
  · exact mono F (union_subset_union (Subset.refl _) subset_union_left) (he hx)
  exact mono F (union_subset_union (Subset.refl _) subset_union_right) (hf hy)

theorem Cost.compose (h : Cost F s n (t : Set K)) (g : Cost F t m X) :
    Cost F s (n+m) X := by
  obtain ⟨u,hu,he⟩ := h
  obtain ⟨v,hv,hf⟩ := g
  refine ⟨u∪v,(card_union_le _ _).trans (Nat.add_le_add hu hv),?_⟩
  apply hf.trans
  apply absorb
  rw [coe_union]
  rintro x (hx|hx)
  · exact mono F (union_subset_union (Subset.refl _) subset_union_left) (he hx)
  exact mem F (mem_union_right _ (mem_union_right _ hx))

end Turaudit.Freedom
