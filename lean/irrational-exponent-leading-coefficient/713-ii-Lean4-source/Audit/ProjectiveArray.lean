module

public import Audit.ProjectiveFour

/-! Encode two tuples of matrices after the common Vandermonde change. Invertibility implies injectivity of the resulting affine inputs in projective coordinates. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Projective
open Finset Matrix Vectors PlaneModel Separation
open scoped Classical
variable {k n d : ℕ} {K R S : Type} [Field K] [CommRing R] [CommRing S]
variable {v : Fin k → K} {U : Bool → Maps k K} {t : Bool → Fin 117 → K}

def column (p : Level.Blocks k K) : Columns k K := fun j => point (p j)

def code (v : Fin k → K) (U : Bool → Maps k K) (t : Bool → Fin 117 → K) : Pair k K :=
  fun p => Sum.elim (fun q : Indices k => match q.2.2 with
    | none => U p.1 q.1 q.2.1 2
    | some i => U p.1 q.1 q.2.1 (if i.2 then 1 else 0) * v q.1^i.1.val)
    (t p.1) p.2

theorem compute (v : Fin k → K) (U : Bool → Maps k K) (t : Bool → Fin 117 → K)
    (z : Input k K) (e : Bool) :
    out (code v U t) z e=act (U e) (column (FieldGrid.picture v z)) := by
  funext j r
  rw [act,column,entry]
  simp only [out,Separation.coeff,code,Sum.elim_inl,Fintype.sum_prod_type,Fintype.sum_bool,
    Bool.false_eq_true,ite_false,ite_true,sum_add_distrib,FieldGrid.picture,
    FieldGrid.lift,mulVec,dotProduct,vandermonde_apply,mul_sum,←mul_assoc]
  ring

theorem free (hv : Function.Injective v) (hu : ∀ e, Regular (U e)) :
    InputFree (code v U t) := by
  intro e z w h
  rw [compute,compute] at h
  apply (FieldGrid.bijective hv).1
  funext j
  exact images (hu e j) (parallel h j (image_ne (hu e j) _) (image_ne (hu e j) _))

end Turaudit.Projective
