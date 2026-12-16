module

public import Audit.ReadoutResult
public import Audit.Rows
public import Audit.Box
public import Audit.Pell

/-! Data for constructing the arithmetic table over an actual extension with a completely visible generator. The size, order and Pell conditions will be supplied from the model parameters. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.LabBuilder
open Finset Module Readout
open scoped Classical
variable {F L : Type} [Field F] [Field L] [Algebra F L]
    {k s d₀ p : ℕ}

structure Seed (k s d₀ p : ℕ) (F L : Type) [Field F] [Field L] [Algebra F L] where
  σ : L ≃ₐ[F] L
  base : Trace.FixedBase σ
  g : Fˣ
  z : L
  ord : orderOf g=s
  dim : s=finrank F L
  nz : z≠0
  eig : σ z=algebraMap F L g*z
  lo : 0<d₀
  hi : d₀<s
  pell : (C k)^2*d₀^2=2*s^2+(C k)^2
  large : bound k*s^2≤p

variable (A : Seed k s d₀ p F L)

def Seed.aut := A.σ.toRingEquiv
def Seed.a0 := algebraMap F L (A.g:F)
def Seed.μ (i : Fin s) : F := (A.g^i.val).val
def Seed.muL (i : Fin s) := algebraMap F L (A.μ i)
def Seed.vec (i : Fin s) := A.z^i.val

include A in
theorem Seed.big : 1<s := by have := A.lo;have := A.hi;omega

include A in
theorem Seed.large_p : 2*s < p := by
  have hb : 10≤bound k := by unfold bound; omega
  have hp := A.large
  have he := A.big
  nlinarith [Nat.mul_le_mul_right (s^2) hb]

theorem Seed.ai : A.a0≠0 := (map_ne_zero_iff _ (algebraMap F L).injective).mpr A.g.ne_zero

theorem Seed.order : orderOf A.a0=s := by
  have hi : Function.Injective (fun a : Fˣ => algebraMap F L a) :=
    fun _ _ h => Units.ext ((algebraMap F L).injective h)
  exact (orderOf_injective ((algebraMap F L).toMonoidHom.comp (Units.coeHom F)) hi A.g).trans A.ord

theorem Seed.pow (i : Fin s) : A.muL i=A.a0^i.val := by
  rw [Seed.muL,Seed.μ,Seed.a0,Units.val_pow_eq_pow_val,map_pow]

theorem Seed.distinct : Function.Injective A.muL := by
  intro i j he
  rw [A.pow,A.pow] at he
  exact Fin.ext (pow_injOn_Iio_orderOf
    (show i.val<orderOf A.a0 by rw [A.order];exact i.isLt)
    (show j.val<orderOf A.a0 by rw [A.order];exact j.isLt) he)

theorem Seed.injective : Function.Injective A.μ :=
  fun _ _ h => A.distinct (congrArg (algebraMap F L) h)

theorem Seed.mu_ne (i : Fin s) : A.μ i≠0 := (A.g^i.val).ne_zero
theorem Seed.vec_ne (i : Fin s) : A.vec i≠0 := pow_ne_zero _ A.nz

theorem Seed.space (i : Fin s) : A.σ (A.vec i)=algebraMap F L (A.μ i)*A.vec i := by
  change A.σ (A.z^i.val)=A.muL i*A.z^i.val
  rw [map_pow,A.eig,mul_pow,A.pow]
  rfl

theorem Seed.eigen (i : Fin s) : Eigen A.aut (A.muL i) :=
  ⟨A.σ.commutes _,A.vec i,A.vec_ne i,A.space i⟩

end Turaudit.LabBuilder
