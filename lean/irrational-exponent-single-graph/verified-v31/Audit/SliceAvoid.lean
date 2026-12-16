module

public import Audit.SliceGood

/-! Only finitely many parameters on proper lines can meet a preassigned finite list of cyclic orbits. An infinite definable slice supplies an independent scalar while avoiding that list. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Slice
open Finset Level Freedom OrbitRows
open scoped Classical
variable {k n : ℕ} [NeZero k] {K F : Type} [Field K] [Field F] [Algebra F K]

def touches (d : Frame k K) (u v : Fin k → K) := Meets (imageOf d u) (imageOf d v)

theorem blocked {d : Frame k K} (hd : Proper d) (t : Finset (Fin k → K)) :
    {u | Affine d u ∧ ∃ v∈t, touches d u v}.Finite := by
  apply Set.Finite.of_finite_image (f:=imageOf d)
  · apply (t.finite_toSet.biUnion (fun v _ => finite_meets (imageOf d v))).subset
    rintro _ ⟨u,⟨_,v,hv,hh⟩,rfl⟩
    exact Set.mem_iUnion₂.mpr ⟨v,hv,hh⟩
  exact fun _ hu _ hv => inject hd hu.1 hv.1

def trial (a : Param k n → K) (b : Aux k → K) (m : Mask k)
    (u : Fin k → K) (z : Unit → K) :=
  restricted a b m u ∧ ∃ i, z ()=u i

theorem supply [IsAlgClosed K] (hr : Room F K) {a : Param k n → K} {b : Aux k → K}
    {m : Mask k} (hd : Proper (b ∘ Sum.inl)) (hi : {u | restricted a b m u}.Infinite) :
    Freedom.Supply F (trial a b m) (touches (b ∘ Sum.inl)) := by
  intro s t _
  let T := (blocked hd t).toFinset
  let V := T.biUnion vals
  obtain ⟨u,hu,i,hz⟩ := (parametric n m).fresh hr (Sum.elim a b) hi (s∪V)
  have ht : u∉T := by
    intro ht
    exact hz (mem F (mem_union_right _ (mem_biUnion.mpr ⟨u,ht,mem_vals u i⟩)))
  have hnot : ¬(Affine (b ∘ Sum.inl) u ∧ ∃ v∈t, touches (b ∘ Sum.inl) u v) :=
    fun h => ht ((blocked hd t).mem_toFinset.mpr h)
  refine ⟨u,fun _ => u i,⟨hu,i,rfl⟩,?_,?_⟩
  · apply algebraicIndependent_unique_type_iff.mpr
    intro h
    exact hz (mono F subset_union_left (closed_mem h))
  intro v hv
  have he : ¬touches (b ∘ Sum.inl) u v := fun h => hnot ⟨hu.1.1,v,hv,h⟩
  exact ⟨he,fun h => he (Meets.symm h)⟩

end Turaudit.Slice
