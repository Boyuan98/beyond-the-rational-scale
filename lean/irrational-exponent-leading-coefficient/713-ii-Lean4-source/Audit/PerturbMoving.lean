module

public import Audit.PerturbGate

/-! A bounded block of distinct hits on one affine chart forces a nonfixed conjugate, independent of the requested local consistency. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Perturb
open Finset Matrix Fibre Slice OrbitRows
open scoped Classical
variable {k n D : ℕ} {K : Type} [Field K]

theorem constant {σ : K ≃+* K} {x : K} (h : σ x=x) (j : Fin k) : conjugate k σ x j=x := by
  rw [conjugate,iterate_eq]
  exact Function.IsFixedPt.iterate h _

def Detects (k n D : ℕ) :=
  ∀ (K I : Type) [Field K] [Fintype I] (A : Gate k n K) (z : I → K),
    D<Fintype.card I → Proper A.d → Function.Injective z → (∀ i, A.hit (z i)) →
      ∃ i, A.σ (z i)≠z i

theorem moving (k n : ℕ) [NeZero k] : ∃ D, Detects k n D := by
  obtain ⟨D,hD⟩ := Slice.diagonal k n
  refine ⟨D,?_⟩
  intro K I _ _ A z hs hd hz hv
  by_contra! he
  obtain ⟨T,hT,ht⟩ := hD (AlgebraicClosure K) _ _ (QE.up K ∘ A.t)
    A.good (hd.map (QE.up K))
  have hm (i : I) : QE.up K (z i)∈T := by
    apply ht
    have hh := (hv i).map (QE.up K)
    rwa [show QE.up K ∘ conjugate k A.σ (z i)=(fun _ => QE.up K (z i)) from
      funext fun j => congrArg (QE.up K) (constant (he i) j)] at hh
  let f := fun i => (⟨_,hm i⟩ : ↥T)
  have hi : Function.Injective f := fun _ _ e =>
    hz ((QE.up K).injective (congrArg Subtype.val e))
  have hb := Fintype.card_le_of_injective _ hi
  rw [Fintype.card_coe] at hb
  exact hs.not_ge (hb.trans hT)

end Turaudit.Perturb
