module

public import Audit.ProjectiveScalar

/-! Uniform first-order tests for existence and the inverse of the first matrix. The field characteristic is not a parameter of the formula. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Projective
open Finset Matrix Level OrbitRows Separation
open scoped Classical
variable {k n m : ℕ} {K L R S : Type} [Field K] [Field L] [CommRing R] [CommRing S]

abbrev Entries (k m : ℕ) := Fin m × Coords k
abbrev Marked (k m : ℕ) := Entries k m ⊕ Fin 3 × Fin 3

def decode (x : Entries k m → R) : Sample k m R := fun i j r => x (i,j,r)

def asMatrix (x : Fin 3 × Fin 3 → R) : Mat R :=
  Matrix.of fun i j => x (i,j)

def existTest (f : Param k n → ℤ) (m : ℕ) : QE.Form (Entries k m) :=
  fun _ _ _ x => Possible f (decode x)

def forceTest [NeZero k] (f : Param k n → ℤ) (m : ℕ) : QE.Form (Marked k m) :=
  fun _ _ _ x => Forces f (decode (x ∘ Sum.inl)) (asMatrix (x ∘ Sum.inr))

theorem existence (f : Param k n → ℤ) (m : ℕ) : QE.Uniform (existTest f m) := by
  intro R _ x
  let s := decode x
  let P : QE.Family R (Unknown k) := fun _ _ _ g b =>
    Solution f (imagesOf g s) (matrices b) (level b)
  have hp : QE.Definable P := fun S _ g b =>
    solution_visible f (imagesOf g s) (matrices b) (level b)
  apply hp.some.iff
  intro w
  exact ⟨fun ⟨b,h⟩ => ⟨_,_,h⟩,fun ⟨A,t,h⟩ => ⟨params A t,h⟩⟩

theorem inverse [NeZero k] (f : Param k n → ℤ) (m : ℕ) : QE.Uniform (forceTest f m) := by
  intro R _ x
  let s := decode (x ∘ Sum.inl)
  let V := asMatrix (x ∘ Sum.inr)
  let P : QE.Family R (Unknown k) := fun _ _ _ g b =>
    Solution f (imagesOf g s) (matrices b) (level b) →
      Scalar (matrices b 0*g.mapMatrix V)
  have hp : QE.Definable P := by
    intro S _ g b
    have he := solution_visible f (imagesOf g s) (matrices b) (level b)
    apply (he.not.or (scalar_visible (matrices b 0) (g.mapMatrix V))).iff
    intro w
    rw [or_iff_not_imp_left,not_not]
    exact Iff.rfl
  apply hp.every.iff
  intro w
  exact ⟨fun h A t => h (params A t),fun h b => h (matrices b) (level b)⟩

end Turaudit.Projective
