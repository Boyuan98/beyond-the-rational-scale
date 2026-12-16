module

public import Audit.FreedomCosts

/-! A proper algebraic relation saves one parameter, even when a tuple repeats entries. Work over the relative algebraic closure of the common data. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Freedom
open Finset
open scoped Classical
variable {F K I : Type} [Field F] [Field K] [Algebra F K] {x : I → K}

theorem grow {D E : IntermediateField F K} {z : K} (h : D≤E)
    (hz : IsAlgebraic D z) : IsAlgebraic E z := by
  let : Algebra D E := (IntermediateField.inclusion h).toRingHom.toAlgebra
  let : IsScalarTower D E K := IsScalarTower.of_algebraMap_eq fun _ => rfl
  exact hz.tower_top E

theorem inside {s : Finset K} {D : IntermediateField F K} (h : D≤span F s)
    {S : Set K} (hS : S⊆span F s) : (cl D S : Set K)⊆span F s := by
  intro z hz
  have hm : IntermediateField.adjoin D S ≤ IntermediateField.extendScalars h :=
    IntermediateField.adjoin_le_iff.mpr hS
  have ha := IntermediateField.isAlgebraic_adjoin_iff.mpr ((mem_cl D).mp hz)
  have ht := grow (F:=D) hm ha
  exact closed_mem (s:=(s : Set K)) ht

theorem dependent [Fintype I] (s : Finset K) (h : ¬AlgebraicIndependent (span F s) x) :
    Cost F s (Fintype.card I-1) (Set.range x) := by
  obtain ⟨B,hB⟩ := (AlgebraicIndependent.matroid (span F s) K).exists_isBasis (vals x)
    (by simp)
  obtain ⟨hi,hb,ha⟩ := AlgebraicIndependent.matroid_isBasis_iff.mp hB
  let hf := (vals x).finite_toSet.subset hb
  let t := hf.toFinset
  have ht : t ⊆ vals x := fun _ hz => hb (hf.mem_toFinset.mp hz)
  have hn : t.card<Fintype.card I := by
    by_contra! hh
    apply h
    have he : t=vals x := eq_of_subset_of_card_le ht ((card_vals x).trans hh)
    have ha : (vals x).card=Fintype.card I := (card_vals x).antisymm (he ▸ hh)
    have hj : Function.Injective x := by
      rw [vals,←card_univ,card_image_iff,coe_univ,Set.injOn_univ] at ha
      exact ha
    apply (algebraicIndependent_subtype_range hj).mp
    have hg : Set.range x=B := by rw [←set_vals,←he];exact hf.coe_toFinset
    rw [hg]
    exact hi
  refine ⟨t,by omega,?_⟩
  have hm := mono F (show s⊆s∪t from subset_union_left)
  have hu : B ⊆ span F (s∪t) := fun _ hz => mem F (mem_union_right _ (hf.mem_toFinset.mpr hz))
  rintro _ ⟨i,rfl⟩
  exact inside hm hu ((mem_cl (span F s)).mpr (ha _ (mem_vals x i)))

end Turaudit.Freedom
