module

public import Audit.ProjectiveUnique

/-! A basis of observations has uniformly bounded cardinality and detects vanishing against all possible columns. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.BasisTest
open Finset Module Submodule MvPolynomial
open scoped Classical
variable {K I H X Y : Type} [Field K]

theorem choose [Fintype H] (v : I → H → K) :
    ∃ s : Finset I, s.card≤Fintype.card H ∧
      ∀ w : H → K, (∀ i∈s, ∑ j, v i j*w j=0) → ∀ i, ∑ j, v i j*w j=0 := by
  obtain ⟨ι,f,hf,hs,hl⟩ := exists_linearIndependent' K v
  let : Finite ι := hl.finite
  let : Fintype ι := Fintype.ofFinite _
  refine ⟨univ.image f,?_,?_⟩
  · rw [card_image_of_injective _ hf,card_univ]
    simpa only [finrank_pi] using hl.fintype_card_le_finrank
  intro w hw i
  have he : v i∈Submodule.span K (Set.range (v ∘ f)) := by
    rw [hs]
    exact subset_span (Set.mem_range_self i)
  refine span_induction (p:=fun x _ => ∑ j, x j*w j=0) ?_ ?_ ?_ ?_ he
  · rintro _ ⟨j,rfl⟩
    exact hw _ (mem_image_of_mem _ (mem_univ j))
  · simp
  · intro x y _ _ hx hy
    simp only [Pi.add_apply,add_mul,sum_add_distrib,hx,hy,add_zero]
  intro a x _ hx
  simp only [Pi.smul_apply,smul_eq_mul,mul_assoc,←mul_sum,hx,mul_zero]

abbrev Pattern (X Y : Type) := MvPolynomial Y (MvPolynomial X ℤ)

def specialized (x : X → K) (y : Y → K) : Pattern X Y →+* K :=
  eval₂Hom (QE.value x) y

theorem one (p : Pattern X Y) (x : I → X → K) :
    ∃ s : Finset I, s.card≤p.support.card ∧
      ∀ y : Y → K, (∀ i∈s, specialized (x i) y p=0) → ∀ i, specialized (x i) y p=0 := by
  let v := fun (i : I) (d : ↥p.support) => QE.value (x i) (p.coeff d.val)
  let w := fun (y : Y → K) (d : ↥p.support) => ∏ j∈d.val.support, y j^d.val j
  have he (i : I) (y : Y → K) : specialized (x i) y p=∑ j, v i j*w y j := by
    change eval₂ (QE.value (x i)) y p=_
    rw [eval₂_eq,←sum_attach]
    rfl
  obtain ⟨s,hs,h⟩ := choose v
  rw [Fintype.card_coe] at hs
  refine ⟨s,hs,?_⟩
  intro y hy i
  rw [he]
  exact h (w y) (fun j hj => (he j y).symm.trans (hy j hj)) i

end Turaudit.BasisTest
