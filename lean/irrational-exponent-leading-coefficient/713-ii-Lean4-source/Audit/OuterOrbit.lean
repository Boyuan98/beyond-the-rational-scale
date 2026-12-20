module

public import Audit.InnerBound
public import Audit.PlaneTower

/-! Trace as an orbit sum in both planes. The chosen generator need not be an absolute Frobenius in the recovered plane. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Outer
open Finset Module PlaneField PlaneModel Local
open scoped Classical
variable {k : ℕ} {F K : Type} [Field F] [Field K] [Fintype F] [Fintype K]
    [Algebra F K] {s : K ≃ₐ[F] K}

theorem enumerate (hs : Trace.FixedBase s) (hd : finrank F K=k) :
    Function.Bijective (fun i : Fin k => s^i.val) := by
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  have he := hd.symm.trans (degree_of_fixed hs)
  refine ⟨?_,?_⟩
  · intro i j h
    exact Fin.ext (pow_injOn_Iio_orderOf (i.isLt.trans_eq he) (j.isLt.trans_eq he) h)
  rw [Fintype.card_fin,←Nat.card_eq_fintype_card,IsGalois.card_aut_eq_finrank,hd]

def orbit (k : ℕ) (τ : K ≃+* K) (x : K) := ∑ i : Fin k, (τ^i.val) x

theorem trace (hs : Trace.FixedBase s) (hd : finrank F K=k) (x : K) :
    algebraMap F K (Algebra.trace F K x)=orbit k s.toRingEquiv x := by
  rw [trace_eq_sum_automorphisms,orbit]
  symm
  apply Fintype.sum_equiv (Equiv.ofBijective _ (enumerate hs hd))
  intro i
  change (s.toRingEquiv^i.val) x = (s^i.val) x
  let ι : (K ≃ₐ[F] K) →* (K ≃+* K) :=
    ⟨⟨AlgEquiv.toRingEquiv,rfl⟩,fun _ _ => rfl⟩
  exact congrArg (fun e : K ≃+* K => e x) (map_pow ι s i.val).symm

def frob (T : Tower k) := FiniteField.frobeniusAlgEquivOfAlgebraic T.a.L T.K

def rot (T : Tower k) := (frob T).toRingEquiv

theorem fixed (T : Tower k) : Trace.FixedBase (frob T) := Trace.frob_base T.a.L T.K

theorem trace_model (T : Tower k) (x : T.K) :
    algebraMap T.a.L T.K (Algebra.trace T.a.L T.K x)=orbit k (rot T) x :=
  trace (fixed T) T.dim x

end Turaudit.Outer
