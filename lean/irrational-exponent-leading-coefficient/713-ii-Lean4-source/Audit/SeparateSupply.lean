module

public import Audit.SeparateTest
public import Audit.SeparateAvoid

/-! For a dense projection, choose independent projected coordinates away from all previously prohibited inputs. A finite obstacle list may depend on every earlier choice. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Separation
open Finset Level Freedom OrbitRows
open scoped Classical
variable {k n d N : ℕ} {R S K F : Type} [CommRing R] [CommRing S] [Field K] [Field F] [Algebra F K]
variable [NeZero k] {b : Pair k K} {a : Param k n → K}
    {π : Fin d → Coord k} {c : Bool}

def Trial (a : Param k n → K) (b : Pair k K) (π : Fin d → Coord k) (c : Bool)
    (z : Input k K) (y : Fin d → K) := Fits a b c z ∧ z ∘ π=y

variable [IsAlgClosed K]

theorem supply (hd : 0<d) (hr : Room F K) (hb : InputFree b)
    (h : ¬QE.Thin (part n π c K (Sum.elim a b))) :
    Freedom.Supply F (Trial a b π c) (touches b) := by
  intro s t _
  let T := (blocked hb t).toFinset
  let v := Sum.elim a b
  let D := s∪(vals v∪T.biUnion vals)
  obtain ⟨y,hy⟩ := Freedom.fresh hr D (Fin d)
  have he : ∀ i, v i∈span F D := fun i =>
    mem F (mem_union_right _ (mem_union_left _ (mem_vals v i)))
  obtain ⟨z,hz,hzy⟩ := (parametric n π c).point v he h y hy
  have hT : z∉T := by
    intro hz
    let i : Fin d := ⟨0,hd⟩
    have hi : y i∈span F D := by
      rw [←hzy]
      exact mem F (mem_union_right _ (mem_union_right _
        (mem_biUnion.mpr ⟨z,hz,mem_vals z (π i)⟩)))
    exact hy.transcendental i (isAlgebraic_algebraMap (⟨_,hi⟩ : span F D))
  have hp : span F s≤span F D := mono F subset_union_left
  let : Algebra (span F s) (span F D) := (IntermediateField.inclusion hp).toRingHom.toAlgebra
  let : IsScalarTower (span F s) (span F D) K := IsScalarTower.of_algebraMap_eq fun _ => rfl
  refine ⟨z,y,⟨hz,hzy⟩,AlgebraicIndependent.restrictScalars
    (algebraMap (span F s) (span F D)).injective hy,?_⟩
  intro w hw
  have ht : ¬touches b z w := fun ht => hT ((blocked hb t).mem_toFinset.mpr
    ⟨fun e => (hz.1 e).1,w,hw,ht⟩)
  exact ⟨ht,fun he => ht he.symm⟩

end Turaudit.Separation
