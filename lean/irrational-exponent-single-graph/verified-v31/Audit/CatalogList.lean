module

public import Audit.CatalogValues

/-! The catalogue is the entire finite subtype of failing tests. The impossible comparison with three distinct variables makes it nonempty for every class, independently of the characteristic and orientation. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Catalog
open SimpleGraph Finset PG Module Selector
open scoped Classical
variable {A X E P L : Type} {n m : ℕ}
variable {u : Script A X E P L} {M : Model} {C : Set Model}

def impossible : Script (Fin 1) (Fin 3) (Fin 0) (Fin 0) (Fin 0) where
  kind _ := false
  arg _ := ![0,1,0,2]
  tree := ⟨Fin.elim0,Fin.elim0,Fin.elim0,Fin.elim0⟩
  apart := fun z => Fin.elim0 z.1
  rooted := ⟨fun j => Fin.elim0 j,fun j => Fin.elim0 j⟩

theorem contradiction (d : Diagram M impossible) : False := by
  have h : d.value 1-d.value 0 = d.value 2-d.value 0 := d.fact 0
  have he : d.value 1=d.value 2 := by
    simpa only [sub_add_cancel] using congrArg (fun z => z+d.value 0) h
  exact (show (1:Fin 3)≠2 by decide) (d.injective he)

def failing (C : Set Model) (m : ℕ) := {t : Test m // ¬ Pass C t.2}

instance (C : Set Model) (m : ℕ) : Fintype (failing C m) := by
  unfold failing
  infer_instance

theorem nonempty (C : Set Model) (hm : 3 ≤ m) : Nonempty (failing C m) := by
  let z : Arity m := ⟨⟨1,by omega⟩,⟨3,by omega⟩,0,0,0⟩
  refine ⟨⟨⟨z,impossible⟩,?_⟩⟩
  rintro ⟨M,_,d|d⟩ <;> exact contradiction (Classical.choice d)

def length (C : Set Model) (m : ℕ) := Fintype.card (failing C m)

theorem positive (C : Set Model) (hm : 3 ≤ m) : 0<length C m :=
  Fintype.card_pos_iff.mpr (nonempty C hm)

abbrev Sheet (n m : ℕ) := Fin n → Test m

def list (C : Set Model) (m : ℕ) : Sheet (length C m) m :=
  fun i => ((Fintype.equivFin (failing C m)).symm i).val

theorem fails (C : Set Model) (m : ℕ) (i : Fin (length C m)) : ¬ Pass C (list C m i).2 :=
  ((Fintype.equivFin (failing C m)).symm i).property

theorem contains {t : Test m} (h : ¬ Pass C t.2) :
    ∃ i, list C m i=t := by
  refine ⟨Fintype.equivFin (failing C m) ⟨t,h⟩,?_⟩
  exact congrArg (fun q : failing C m => q.val)
    ((Fintype.equivFin (failing C m)).symm_apply_apply ⟨t,h⟩)

end Turaudit.Catalog
