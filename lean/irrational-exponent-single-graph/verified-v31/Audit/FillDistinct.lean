module

public import Audit.LeafStock
public import Audit.AvoidSelector

/-! A finite greedy extension. Values on a prescribed subset stay fixed. Each new value is tested against the whole previous array, including placeholders, so a single order-independent bound on exclusions suffices. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.ForestFill
open SimpleGraph Finset Transport Boards Routing Selector LeafSupply
open scoped Classical
variable {I Q : Type*} {S : I → Prop} {f : I → Q} {H : I → Q → Prop} {C : Q → Q → Prop}

theorem extend_part
    (hc : ∀ x y, C x y → C y x)
    (h : ∀ i, ¬S i → ∀ g : I → Q, ∃ q, H i q ∧ ∀ j, C q (g j))
    (f : I → Q) (R : Finset I) (hr : ∀ i∈R, ¬S i) :
    ∃ g : I → Q, (∀ i∉R, g i=f i) ∧
      ∀ i∈R, H i (g i) ∧ ∀ j, i≠j → C (g i) (g j) := by
  induction R using Finset.induction_on with
  | empty => exact ⟨f,by simp⟩
  | @insert i R hi ih =>
    obtain ⟨g,hg,hh⟩ := ih (fun j hj => hr j (mem_insert_of_mem hj))
    obtain ⟨q,hq,hq'⟩ := h i (hr i (mem_insert_self _ _)) g
    refine ⟨Function.update g i q,?_,?_⟩
    · intro j hj
      obtain ⟨hne,hR⟩ := not_or.mp (mt mem_insert.mpr hj)
      rw [Function.update_of_ne hne,hg j hR]
    · intro j hj
      rcases mem_insert.mp hj with rfl|hj
      · rw [Function.update_self]
        exact ⟨hq,fun k hk => by rw [Function.update_of_ne hk.symm];exact hq' k⟩
      · have hn : j≠i := fun e => hi (e ▸ hj)
        rw [Function.update_of_ne hn]
        refine ⟨(hh j hj).1,?_⟩
        intro k hk
        by_cases he : k=i
        · subst k
          rw [Function.update_self]
          exact hc _ _ (hq' j)
        rw [Function.update_of_ne he]
        exact (hh j hj).2 _ hk

theorem extend [Fintype I] (S : I → Prop) (H : I → Q → Prop) (C : Q → Q → Prop)
    (hc : ∀ x y, C x y → C y x) (f : I → Q)
    (h : ∀ i, ¬S i → ∀ g : I → Q, ∃ q, H i q ∧ ∀ j, C q (g j)) :
    ∃ g : I → Q, (∀ i, S i → g i=f i) ∧
      ∀ i, ¬S i → H i (g i) ∧ ∀ j, i≠j → C (g i) (g j) := by
  obtain ⟨g,hg,he⟩ := extend_part hc h f (univ.filter (fun i => ¬S i))
    (fun _ hi => (on_filter.mp hi).2)
  exact ⟨g,fun i hi => hg i (fun h => (on_filter.mp h).2 hi),
    fun i hi => he i (on_filter.mpr ⟨mem_univ _,hi⟩)⟩

theorem extend_inj [Fintype I] (S : I → Prop) (H : I → Q → Prop) (f : I → Q)
    (hi : Set.InjOn f {i | S i})
    (h : ∀ i, ¬S i → ∀ g : I → Q, ∃ q, H i q ∧ ∀ j, q≠g j) :
    ∃ g : I → Q, (∀ i, S i → g i=f i) ∧ (∀ i, ¬S i → H i (g i)) ∧ Function.Injective g := by
  obtain ⟨g,hg,he⟩ := extend S H Ne (fun _ _ => Ne.symm) f h
  refine ⟨g,hg,fun i hi => (he i hi).1,?_⟩
  intro i j hij
  by_contra hh
  have h₁ : S i := of_not_not fun h => (he i h).2 j hh hij
  have h₂ : S j := of_not_not fun h => (he j h).2 i (Ne.symm hh) hij.symm
  rw [hg i h₁,hg j h₂] at hij
  exact hh (hi h₁ h₂ hij)

end Turaudit.ForestFill
