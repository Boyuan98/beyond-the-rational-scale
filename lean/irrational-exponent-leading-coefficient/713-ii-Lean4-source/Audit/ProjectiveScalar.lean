module

public import Audit.ProjectiveVisible

/-! Use a scalar multiple of the identity for the product in the named-to-model direction. The inverse frame itself is a parameter. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Projective
open Finset Matrix Level OrbitRows Separation
open scoped Classical
variable {k n m : ℕ} {K L R S : Type} [Field K] [Field L] [CommRing R] [CommRing S]

def Scalar (M : Mat R) := ∃ d : R, d≠0 ∧ M=d • (1:Mat R)

theorem scalar_iff (M : Mat R) :
    Scalar M ↔ M 0 0≠0 ∧ ∀ i j, M i j=M 0 0*(1:Mat R) i j := by
  constructor
  · rintro ⟨d,hd,rfl⟩
    simp [hd]
  rintro ⟨h,h'⟩
  exact ⟨_,h,Matrix.ext h'⟩

theorem scalar_visible (A V : Mat R) :
    QE.Visible fun w : QE.Env R => Scalar (w.φ.mapMatrix A*w.φ.mapMatrix V) := by
  let M := A*V
  have h := QE.all fun i => QE.all fun j =>
    QE.atom (M i j-M 0 0*(1:Mat R) i j)
  apply ((QE.atom (M 0 0)).not.and h).iff
  intro w
  rw [←map_mul,scalar_iff]
  have hone (i j : Fin 3) : w.φ ((1:Mat R) i j)=(1:Mat w.K) i j := by
    exact congrArg (fun u : Mat w.K => u i j) (map_one w.φ.mapMatrix)
  simp only [M,map_sub,map_mul w.φ,hone,sub_eq_zero,RingHom.mapMatrix_apply,Matrix.map_apply]

theorem scalar_back (g : K →+* L) {A V : Mat K}
    (h : Scalar (g.mapMatrix A*g.mapMatrix V)) : Scalar (A*V) := by
  rw [←map_mul,scalar_iff] at h
  rw [scalar_iff]
  refine ⟨fun e => h.1 (by change g ((A*V) 0 0)=0;rw [e,map_zero]),?_⟩
  intro i j
  apply g.injective
  have he : g ((1:Mat K) i j)=(1:Mat L) i j :=
    congrArg (fun u : Mat L => u i j) (map_one g.mapMatrix)
  rw [map_mul,he]
  exact h.2 i j

def Possible (f : Param k n → ℤ) (s : Sample k m K) := ∃ A t, Solution f s A t

def Forces [NeZero k] (f : Param k n → ℤ) (s : Sample k m K) (V : Mat K) :=
  ∀ A t, Solution f s A t → Scalar (A 0*V)

end Turaudit.Projective
