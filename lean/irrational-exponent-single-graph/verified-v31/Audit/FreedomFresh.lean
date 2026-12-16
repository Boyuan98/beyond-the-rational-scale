module

public import Audit.FreedomRank

/-! Independent tuples of any prescribed finite length over any finite parameter set in one ambient field. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Freedom
open Finset
open scoped Classical
variable {F K I : Type} [Field F] [Field K] [Algebra F K] {x : I → K}

theorem closed_mem {s : Set K} {z : K} (h : IsAlgebraic (cl F s) z) : z∈cl F s := by
  have hz : z∈algebraicClosure (algebraicClosure (IntermediateField.adjoin F s) K) K :=
    mem_algebraicClosure_iff.mpr h
  rw [algebraicClosure.algebraicClosure_eq_bot] at hz
  obtain ⟨t,rfl⟩ := IntermediateField.mem_bot.mp hz
  exact t.property

theorem combine {J : Type} {y : J → K} {E D : IntermediateField F K} (h : E≤D)
    (hx : AlgebraicIndependent E x) (hxD : ∀ i, x i ∈ D) (hy : AlgebraicIndependent D y) :
    AlgebraicIndependent E (Sum.elim y x) := by
  let : Algebra E D := (IntermediateField.inclusion h).toRingHom.toAlgebra
  let : IsScalarTower E D K := IsScalarTower.of_algebraMap_eq fun _ => rfl
  exact hx.sumElim_of_tower (S:=D) (Set.range_subset_iff.mpr fun i => ⟨⟨_,hxD i⟩,rfl⟩) hy

theorem some_tuple (hr : Room F K) (s : Finset K) (n : ℕ) :
    ∃ x : Fin n → K, AlgebraicIndependent (cl F (s : Set K)) x := by
  induction n with
  | zero => exact ⟨fun _ => 0,algebraicIndependent_empty_type⟩
  | succ n ih =>
    obtain ⟨x,hx⟩ := ih
    let t := s∪vals x
    obtain ⟨a,ha⟩ := outside hr t
    have hy : AlgebraicIndependent (cl F (t : Set K)) (fun _ : Unit => a) :=
      algebraicIndependent_unique_type_iff.mpr (fun h => ha (closed_mem h))
    have ht : cl F (s : Set K)≤cl F (t : Set K) := cl_mono fun _ h => mem_union_left _ h
    have hi := combine ht hx
      (fun i => contained F (t : Set K) (mem_union_right _ (mem_vals x i))) hy
    let e : Fin (n+1) ≃ Unit ⊕ Fin n := Fintype.equivOfCardEq (by simp [add_comm])
    exact ⟨_,hi.comp e e.injective⟩

theorem fresh (hr : Room F K) (s : Finset K) (I : Type) [Finite I] :
    ∃ x : I → K, AlgebraicIndependent (cl F (s : Set K)) x := by
  let : Fintype I := Fintype.ofFinite _
  obtain ⟨x,hx⟩ := some_tuple hr s (Fintype.card I)
  exact ⟨_,hx.comp (Fintype.equivFin I) (Fintype.equivFin I).injective⟩

end Turaudit.Freedom
