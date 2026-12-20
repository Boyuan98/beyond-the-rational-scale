module

public import Audit.FreedomClosure

/-! The basic parameter count. Repeated values among the generators are harmless. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Freedom
open Finset
open scoped Classical
variable {F K I : Type} [Field F] [Field K] [Algebra F K] {x : I → K}

def vals [Fintype I] (x : I → K) := univ.image x

omit [Field K] in
theorem mem_vals [Fintype I] (x : I → K) (i : I) : x i ∈ vals x :=
  mem_image_of_mem _ (mem_univ i)

omit [Field K] in
theorem set_vals [Fintype I] (x : I → K) : (vals x : Set K)=Set.range x := by
  simp [vals]

omit [Field K] in
theorem card_vals [Fintype I] (x : I → K) : (vals x).card ≤ Fintype.card I :=
  card_image_le.trans (le_of_eq card_univ)

theorem independent_card [Fintype I] (hx : AlgebraicIndependent F x)
    (s : Finset K) (h : ∀ i, x i∈cl F s) : Fintype.card I ≤ s.card := by
  have hi : (AlgebraicIndependent.matroid F K).Indep (vals x) := by
    rw [AlgebraicIndependent.matroid_indep_iff,set_vals]
    exact hx.to_subtype_range
  have hs : (vals x : Set K) ⊆ (AlgebraicIndependent.matroid F K).closure s := by
    rw [set_vals,←closure]
    exact Set.range_subset_iff.mpr h
  have ht := hi.encard_le_eRk_of_subset hs
  rw [Matroid.eRk_closure_eq] at ht
  have he := ht.trans (Matroid.eRk_le_encard _ _)
  rw [Set.encard_coe_eq_coe_finsetCard,Set.encard_coe_eq_coe_finsetCard,
    vals,card_image_of_injective _ hx.injective,card_univ] at he
  exact_mod_cast he

def Room (F K : Type) [Field F] [Field K] [Algebra F K] :=
  ∃ z : ℕ → K, AlgebraicIndependent F z

theorem outside (hr : Room F K) (s : Finset K) : ∃ t : K, t∉cl F s := by
  obtain ⟨z,hz⟩ := hr
  by_contra! h
  have hi := hz.comp (@Fin.val (s.card+1)) Fin.val_injective
  have := independent_card hi s (fun i => h _)
  rw [Fintype.card_fin] at this
  exact (Nat.not_succ_le_self _) this

end Turaudit.Freedom
