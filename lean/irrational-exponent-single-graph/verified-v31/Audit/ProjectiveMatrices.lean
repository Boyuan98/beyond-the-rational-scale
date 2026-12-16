module

public import Audit.FieldGridExpansion

/-! The array acts from named coordinates into the model. Only its first factor has to be determined projectively. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Projective
open Finset Matrix Vectors PlaneModel Separation
open scoped Classical
variable {k n d : ℕ} {K R S : Type} [Field K] [CommRing R] [CommRing S]

abbrev Mat (R : Type) := Matrix (Fin 3) (Fin 3) R
abbrev Maps (k : ℕ) (R : Type) := Fin k → Mat R

def act (A : Maps k R) (x : Columns k R) : Columns k R := fun j => A j *ᵥ x j

def change (g : R →+* S) (A : Maps k R) : Maps k S := fun j => g.mapMatrix (A j)

def Regular (A : Maps k R) := ∀ j, (A j).det≠0

def Equivalent (A B : Mat K) := ∃ s : K, s≠0 ∧ A=s • B

theorem inj {A : Mat K} (h : A.det≠0) : Function.Injective A.mulVec :=
  mulVec_injective_of_isUnit ((isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr h))

theorem image_ne {A : Mat K} (h : A.det≠0) (z : K × K) : A *ᵥ point z≠0 :=
  fun e => point_ne z (inj h (e.trans (mulVec_zero _).symm))

theorem images {A : Mat K} (h : A.det≠0) {x y : K × K}
    (he : Rel (A *ᵥ point x) (A *ᵥ point y)) : x=y := by
  obtain ⟨s,hs,hx⟩ := he
  rw [←mulVec_smul] at hx
  exact point_eq ⟨s,hs,inj h hx⟩

theorem parallel {x y : Columns k K} (he : Parallel x y) (j : Fin k)
    (hx : x j≠0) (hy : y j≠0) : Rel (x j) (y j) := by
  by_contra h
  obtain ⟨r,s,ht⟩ := RichLine.unequal hx hy h
  exact ht (sub_eq_zero.mp (he j r s))

end Turaudit.Projective
