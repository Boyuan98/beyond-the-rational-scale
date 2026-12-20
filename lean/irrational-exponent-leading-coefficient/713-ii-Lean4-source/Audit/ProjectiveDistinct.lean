module

public import Audit.ProjectiveArray

/-! A cyclic permutation cannot identify the two projective arrays identically. A nonzero shift is ruled out by varying one input while keeping the other fixed. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Projective
open Finset Matrix Vectors PlaneModel Separation
open scoped Classical
variable {k n d : ℕ} {K R S : Type} [Field K] [CommRing R] [CommRing S]
variable {v : Fin k → K} {U : Bool → Maps k K} {t : Bool → Fin 117 → K}
variable [NeZero k]

theorem distinct (hv : Function.Injective v) (hu : ∀ e, Regular (U e))
    (he : ¬Equivalent (U false 0) (U true 0)) : Distinct (code v U t) := by
  intro u
  by_contra! h
  have ht (x : Level.Blocks k K) :
      Rel (U false u *ᵥ point (x u)) (U true 0 *ᵥ point (x 0)) := by
    obtain ⟨z,rfl⟩ := (FieldGrid.bijective hv).2 x
    have hz := h z
    rw [compute,compute] at hz
    have hi := parallel hz 0 (image_ne (hu false (u+0)) _) (image_ne (hu true 0) _)
    simp only [offset,act,column,add_zero] at hi
    exact hi
  by_cases e : u=0
  · subst u
    exact he (four (hu true 0) (fun z => ht (fun _ => z)))
  let x : Level.Blocks k K := fun i => if i=u then (1,0) else (0,0)
  have h₁ : Rel (U false u *ᵥ point (1,0)) (U true 0 *ᵥ point (0,0)) := by
    simpa only [x,ite_true,Ne.symm e,ite_false] using ht x
  have h₀ := ht (fun _ => (0,0))
  exact one_ne_zero (congrArg Prod.fst (images (hu false u) (h₁.trans h₀.symm)))

theorem valid (hv : Function.Injective v) (hu : ∀ e, Regular (U e))
    (he : ¬Equivalent (U false 0) (U true 0)) : Valid (code v U t) :=
  ⟨free hv hu,distinct hv hu he⟩

end Turaudit.Projective
