module

public import Audit.FreedomMod

/-! Each independent linear constraint with known right side saves one parameter. The generators are lifted from a basis of the image modulo constants. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Freedom
open Finset
open scoped Classical
open Module
variable {F K I J : Type} [Field F] [Field K] [Algebra F K] [Fintype I]

theorem representations (D : IntermediateField F K) (x : I → K) :
    ∃ g : Fin (finrank D (LinearMap.range (reduce D x))) → K,
      ∀ i, ∃ c : Fin (finrank D (LinearMap.range (reduce D x))) → D,
        (x i - ∑ j, (c j:K)*g j)∈D := by
  let V := LinearMap.range (reduce D x)
  let b := finBasis D V
  choose g hg using fun j => (constants D).mkQ_surjective (b j).val
  refine ⟨g,?_⟩
  intro i
  let v : V := ⟨_,in_range D x i⟩
  have hv : v∈Submodule.span D (Set.range b) := by rw [b.span_eq];exact Submodule.mem_top
  obtain ⟨c,hc⟩ := (Submodule.mem_span_range_iff_exists_fun D).mp hv
  refine ⟨c,?_⟩
  rw [←constant_iff D,←Submodule.Quotient.eq]
  change v.val=(constants D).mkQ _
  apply Eq.trans (congrArg (fun y : V => y.val) hc.symm)
  rw [Submodule.coe_sum,map_sum]
  exact sum_congr rfl fun j _ => by
    rw [Submodule.coe_smul,←hg,←map_smul]
    rfl

theorem linear_cost (s : Finset K) (x : I → K) :
    Cost F s (finrank (span F s) (LinearMap.range (reduce (span F s) x))) (Set.range x) := by
  obtain ⟨g,hg⟩ := representations (span F s) x
  refine ⟨vals g, (card_vals g).trans (le_of_eq (Fintype.card_fin _)),?_⟩
  rintro _ ⟨i,rfl⟩
  obtain ⟨c,hc⟩ := hg i
  have h := mono F (show s⊆s∪vals g from subset_union_left)
  have hs : (∑ j, (c j:K)*g j)∈span F (s∪vals g) := by
    exact sum_mem fun j _ => mul_mem (h (c j).property) (mem F (mem_union_right _ (mem_vals g j)))
  simpa only [sub_add_cancel] using! add_mem (h hc) hs

theorem equations [Fintype J] (s : Finset K) (x : I → K) (m : J → I → span F s)
    (hi : LinearIndependent (span F s) m)
    (hm : ∀ j, (∑ i, (m j i:K)*x i)∈span F s) :
    Fintype.card J≤Fintype.card I ∧
    Cost F s (Fintype.card I - Fintype.card J) (Set.range x) := by
  let L := reduce (span F s) x
  let y : J → LinearMap.ker L := fun j => ⟨m j,(in_kernel _ _ _).mpr (hm j)⟩
  have hy : LinearIndependent (span F s) y := LinearIndependent.of_comp (LinearMap.ker L).subtype hi
  have hr := L.finrank_range_add_finrank_ker
  rw [finrank_pi] at hr
  have hh := hy.fintype_card_le_finrank
  exact ⟨by omega,(linear_cost s x).more (by change finrank _ (LinearMap.range L)≤_;omega)⟩

end Turaudit.Freedom
