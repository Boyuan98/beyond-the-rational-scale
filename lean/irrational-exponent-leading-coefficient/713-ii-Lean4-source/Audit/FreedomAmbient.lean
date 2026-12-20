module

public import Audit.FreedomFresh
public import Audit.QEInteger

/-! One large algebraically closed extension, in arbitrary characteristic. Over the rationals generic points give integral choices valid in large characteristic. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Freedom
open Finset
open scoped Classical
variable {F K I : Type} [Field F] [Field K] [Algebra F K]

abbrev Big (F : Type) [Field F] := AlgebraicClosure (FractionRing (MvPolynomial ℕ F))

theorem big (F : Type) [Field F] : Room F (Big F) := by
  let R := MvPolynomial ℕ F
  let L := FractionRing R
  let ι := IsScalarTower.toAlgHom F R L
  let κ := IsScalarTower.toAlgHom F L (Big F)
  have hi : Function.Injective ι := IsFractionRing.injective R L
  have hj : Function.Injective κ := κ.injective
  exact ⟨_,((MvPolynomial.algebraicIndependent_X ℕ F).map' hi).map' hj⟩

theorem generic (hr : Room F K) (I : Type) [Finite I] :
    ∃ x : I → K, AlgebraicIndependent F x := by
  obtain ⟨x,hx⟩ := fresh hr ∅ I
  rw [coe_empty] at hx
  exact ⟨x,AlgebraicIndependent.restrictScalars (algebraMap F (cl F (∅ : Set K))).injective hx⟩

theorem over_int {K : Type} [Field K] [CharZero K] {x : I → K}
    (hx : AlgebraicIndependent ℚ x) : Function.Injective (QE.value x) := by
  have hz : AlgebraicIndependent ℤ x :=
    AlgebraicIndependent.restrictScalars (FaithfulSMul.algebraMap_injective ℤ ℚ) hx
  exact hz

theorem specialize {P : QE.Form I} [Finite I] (hv : QE.Uniform P)
    (h : ∀ x : I → Big ℚ, AlgebraicIndependent ℚ x → P (Big ℚ) x) :
    ∃ (c : I → ℤ) (p : ℕ), ∀ (L : Type) [Field L] [IsAlgClosed L],
      p<ringChar L → P L (Int.castRingHom L ∘ c) := by
  have hr : Room ℚ (Big ℚ) := by
    convert big ℚ using 1
    exact Subsingleton.elim _ _
  have hh : ∀ (K : Type) [Field K] [CharZero K], Room ℚ K → ∃ x : I → K, AlgebraicIndependent ℚ x :=
    fun _ _ _ h => generic h I
  obtain ⟨x,hx⟩ := hh (Big ℚ) hr
  exact hv.specialize x (over_int hx) (h x hx)

end Turaudit.Freedom
