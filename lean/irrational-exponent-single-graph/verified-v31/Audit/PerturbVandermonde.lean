module

public import Audit.PerturbGrid
public import Audit.FibreException

/-! The grid variables are in the exponent slots. The same index set, after the invertible transformation, indexes the conjugate polynomials. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Perturb
open Finset Matrix Fibre Slice OrbitRows
open scoped Classical
variable {k b m n : ℕ} {K : Type} [Field K]

def transform (b m : ℕ) (z : Fin k → K) : (Coef k b m → K) →ₗ[K] (Coef k b m → K) where
  toFun u := fun v => Fibre.eval (fun l => u (v.1,l,v.2.2)) (z v.2.1)
  map_add' x y := by
    funext v
    simp only [Fibre.eval,Pi.add_apply,mul_add,sum_add_distrib]
  map_smul' r x := by
    funext v
    simp only [Fibre.eval,Pi.smul_apply,smul_eq_mul,RingHom.id_apply,mul_sum]
    exact sum_congr rfl fun _ _ => by ring

theorem onto (b m : ℕ) {z : Fin k → K} (hz : Function.Injective z) :
    Function.Surjective (transform b m z) := by
  have hv : Function.Surjective (vandermonde z).mulVec :=
    mulVec_surjective_iff_isUnit.mpr ((isUnit_iff_isUnit_det _).mpr
      (isUnit_iff_ne_zero.mpr (det_vandermonde_ne_zero_iff.mpr hz)))
  intro p
  choose u hu using fun i l => hv (fun j => p (i,j,l))
  exact ⟨fun v => u v.1 v.2.2 v.2.1,funext fun v => congrFun (hu v.1 v.2.2) v.2.1⟩

abbrev Attempt (k b m D : ℕ) := Coef k b m → Fin (D+1)

theorem trial (n : ℕ) (L : Finset (Fin k)) (hL : L.card<k) (hk : b*117+1=k) (hm : k<m) :
    ∃ D, ∀ (K : Type) [Field K] [IsAlgClosed K] (a : Param k n → K)
      (d : Frame k K) (t : Fin 117 → K) (p : Coef k b m → K) (z : Fin k → K),
      Good a → Proper d → Function.Injective z → D<ringChar K →
      ∃ u : Attempt k b m D, ¬Bad L (setup a d t)
        (p+transform b m z (fun i => ((u i).val:K))) := by
  obtain ⟨D,hd⟩ := Fibre.exception n L hL hk hm
  refine ⟨D,?_⟩
  intro K _ _ a d t p z h hp hz hc
  obtain ⟨f,hf,he,hb⟩ := hd K a d t h hp
  obtain ⟨v,hv⟩ := grid hc he hf p _ (onto b m hz)
  exact ⟨v,fun h => hv (hb _ h)⟩

end Turaudit.Perturb
