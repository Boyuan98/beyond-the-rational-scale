module

public import Audit.ProjectiveWitness

/-! Conjugate the actual inverse scene matrix. Common scaling of the homogeneous point is allowed to vary with the input. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Projective
open Finset Matrix Vectors PlaneModel Separation
open scoped Classical
variable {k n m : ℕ} {R K : Type} [Field R] [Field K]
    {U : Vec K ≃ₗ[K] Vec K} {A B : Mat K}
open Level

def cycle (k : ℕ) (σ : K ≃+* K) (z : Vec K) : Columns k K :=
  fun j => Vectors.via (σ^j.val) z

def copies (k : ℕ) (σ : K ≃+* K) (A : Mat K) : Maps k K :=
  fun j => (σ^j.val).toRingHom.mapMatrix A

theorem cycle_action (k : ℕ) (σ : K ≃+* K) (A : Mat K) (z : Vec K) :
    act (copies k σ A) (cycle k σ z)=cycle k σ (A *ᵥ z) := by
  funext j r
  exact ((σ^j.val).toRingHom.map_mulVec A z r).symm

theorem copies_regular (k : ℕ) (σ : K ≃+* K) (h : A.det≠0) :
    Regular (copies k σ A) := by
  intro j
  rw [copies,←RingHom.map_det]
  exact (map_ne_zero_iff _ (σ^j.val).toRingHom.injective).mpr h

theorem copies_zero [NeZero k] (σ : K ≃+* K) (A : Mat K) : copies k σ A 0=A := by
  rw [copies,Fin.val_zero,pow_zero]
  rfl

theorem cycle_test (σ : K ≃+* K) {z : Vec K} {a : OrbitRows.Param k n → ℤ} {p : K × K} {t : Fin 117 → K}
    (h : Rel z (U (point p))) (hp : score (OrbitRows.toSystem a) (twist σ p)=t) :
    Test (Int.castRingHom K ∘ a) (copies k σ (matrix U.symm)) t (cycle k σ z) := by
  rw [Test,cycle_action,matrix_apply]
  obtain ⟨s,hs,he⟩ := RichLine.lift U h
  rw [he]
  have hh (j : Fin k) : (σ^j.val) s≠0 :=
    (map_ne_zero_iff _ (σ^j.val).injective).mpr hs
  have hc (j : Fin k) : cycle k σ (s • point p) j 2=(σ^j.val) s := by
    change (σ^j.val) (s*1)=_
    rw [mul_one]
  have ht : read (cycle k σ (s • point p))=twist σ p := by
    funext j
    apply Prod.ext
    · change (σ^j.val) (s*p.1)/cycle k σ (s • point p) j 2=(σ^j.val) p.1
      rw [hc,map_mul,mul_div_cancel_left₀ _ (hh j)]
    change (σ^j.val) (s*p.2)/cycle k σ (s • point p) j 2=(σ^j.val) p.2
    rw [hc,map_mul,mul_div_cancel_left₀ _ (hh j)]
  exact ⟨fun j => (hc j).trans_ne (hh j),by rw [ht,←OrbitRows.score_eq];exact hp⟩

end Turaudit.Projective
