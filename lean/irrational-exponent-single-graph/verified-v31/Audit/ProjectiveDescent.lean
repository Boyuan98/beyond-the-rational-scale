module

public import Audit.ProjectiveInverse

/-! Descent uses uniqueness only for the first matrix, modulo nonzero scalar. No solution at the original level over the recovered field is asserted. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Projective
open Finset Matrix Vectors PlaneModel Separation
open scoped Classical
variable {k n m : ℕ} {R K : Type} [Field R] [Field K]
    {U : Vec K ≃ₗ[K] Vec K} {A B : Mat K}
open OrbitRows

theorem descend [Algebra R K] {σ : K ≃ₐ[R] K} (h : Trace.FixedBase σ)
    (ha : A.det≠0) (he : Equivalent (σ.toRingEquiv.toRingHom.mapMatrix A) A) :
    ∃ B : Mat R, B.det≠0 ∧ Equivalent A ((algebraMap R K).mapMatrix B) := by
  obtain ⟨s,hs,he⟩ := he
  obtain ⟨j,hj⟩ := row_ne ha
  have hf (i r : Fin 3) : σ (A i r)=s*A i r :=
    congrArg (fun M : Mat K => M i r) he
  have ht (i r : Fin 3) : σ (A i r/A 2 j)=A i r/A 2 j := by
    rw [map_div₀,hf,hf,mul_div_mul_left _ _ hs]
  choose b hb using fun i r => h _ (ht i r)
  let B : Mat R := Matrix.of b
  have hB : A=A 2 j • (algebraMap R K).mapMatrix B := by
    ext i r
    change A i r=A 2 j*algebraMap R K (b i r)
    rw [hb,mul_div_cancel₀ _ hj]
  refine ⟨B,?_,_,hj,hB⟩
  intro hz
  apply ha
  conv_lhs => rw [hB]
  rw [det_smul,←RingHom.map_det,hz,map_zero,mul_zero]

theorem descend_sample [Fintype R] [NeZero k] {f : Param k n → ℤ} {s : Sample k m R}
    (hp : Possible f (imagesOf (QE.up R) s))
    (hu : Unique f (imagesOf (QE.up R) s)) :
    ∃ V : Vec R ≃ₗ[R] Vec R, Forces f (imagesOf (QE.up R) s) ((QE.up R).mapMatrix (matrix V)) := by
  obtain ⟨A,t,ha⟩ := hp
  let σ := FiniteField.frobeniusAlgEquivOfAlgebraic R (AlgebraicClosure R)
  let g := σ.toRingEquiv.toRingHom
  have hh : imagesOf g (imagesOf (QE.up R) s)=imagesOf (QE.up R) s :=
    funext fun _ => funext fun _ => funext fun _ => σ.commutes _
  have ht := ha.map g
  rw [hh] at ht
  obtain ⟨B,hB,r,hr,he⟩ := descend (Trace.frob_base R (AlgebraicClosure R))
    (ha.1 0) (hu _ _ _ _ ht ha)
  obtain ⟨V,rfl⟩ := as_equiv hB
  refine ⟨V.symm,?_⟩
  intro U u hU
  obtain ⟨d,hd,h⟩ := hu _ _ _ _ hU ha
  refine ⟨d*r,mul_ne_zero hd hr,?_⟩
  rw [h,he,smul_smul,Matrix.smul_mul,←map_mul,cancel,map_one]

end Turaudit.Projective
