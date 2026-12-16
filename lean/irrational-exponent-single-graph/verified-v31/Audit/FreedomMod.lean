module

public import Audit.FreedomCosts

/-! Count generators for a tuple modulo the known field, using the dimension of its linear span in that quotient. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Freedom
open Finset
open scoped Classical
open Module
variable {F K I : Type} [Field F] [Field K] [Algebra F K] [Fintype I]

def constants (D : IntermediateField F K) := LinearMap.range (Algebra.linearMap D K)

theorem constant_iff (D : IntermediateField F K) (z : K) : z∈constants D ↔ z∈D := by
  constructor
  · rintro ⟨u,rfl⟩
    exact u.property
  exact fun hz => ⟨⟨_,hz⟩,rfl⟩

def addEntries (D : IntermediateField F K) (x : I → K) : (I → D) →ₗ[D] K :=
  ∑ i, (LinearMap.proj i).smulRight (x i)

theorem compute (D : IntermediateField F K) (x : I → K) (w : I → D) :
    addEntries D x w=∑ i, (w i:K) * x i := by
  rw [addEntries,LinearMap.sum_apply]
  exact sum_congr rfl fun i _ => Algebra.smul_def (w i) (x i)

def reduce (D : IntermediateField F K) (x : I → K) :=
  (constants D).mkQ.comp (addEntries D x)

theorem in_kernel (D : IntermediateField F K) (x : I → K) (w : I → D) :
    w ∈ LinearMap.ker (reduce D x) ↔ (∑ i, (w i:K)*x i) ∈ D := by
  rw [LinearMap.mem_ker,reduce,LinearMap.comp_apply,Submodule.mkQ_apply,
    Submodule.Quotient.mk_eq_zero,constant_iff,compute]

theorem in_range (D : IntermediateField F K) (x : I → K) (i : I) :
    (constants D).mkQ (x i) ∈ LinearMap.range (reduce D x) := by
  refine ⟨fun j => if j=i then 1 else 0,?_⟩
  rw [reduce,LinearMap.comp_apply,compute]
  apply congrArg (constants D).mkQ
  rw [sum_eq_single i]
  · simp
  · intro j _ hj
    simp [hj]
  · simp

end Turaudit.Freedom
