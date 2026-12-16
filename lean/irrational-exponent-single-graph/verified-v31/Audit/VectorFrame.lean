module

public import Audit.VectorReps

/-! The common change of frame in §10.4. The input axes are the normalized A, B, D forms. The anchor and the reference index need not be the same point. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Vectors
open Finset PG Module Matrix
open scoped Classical
variable {K : Type} [Field K] {a b c d : Vec K}
variable {V : Type} [AddCommGroup V] [Module K V]
  (T : Axes K V) (s t δ : K)

def changeMap : V →ₗ[K] Vec K :=
  LinearMap.pi (φ:=fun _ : Fin 3 => K) ![δ⁻¹ • (T.d - s • T.b - t • T.a),T.a,T.b]

theorem change_apply (x : V) : changeMap T s t δ x=
    ![(T.d x-s*T.b x-t*T.a x)/δ,T.a x,T.b x] := by
  funext i
  fin_cases i <;> simp [changeMap,div_eq_inv_mul]

variable [FiniteDimensional K V] (dim : finrank K V=3) (hδ : δ≠0)

include dim hδ in
theorem change_inj : Function.Injective (changeMap T s t δ) := by
  intro x y e
  rw [change_apply,change_apply] at e
  have e₁ : T.a x=T.a y := congrFun e 1
  have e₂ : T.b x=T.b y := congrFun e 2
  have e₀ : (T.d x-s*T.b x-t*T.a x)/δ=(T.d y-s*T.b y-t*T.a y)/δ := congrFun e 0
  rw [e₁,e₂] at e₀
  have e₃ : T.d x=T.d y := by
    simpa using (mul_right_cancel₀ hδ ((div_eq_div_iff hδ hδ).mp e₀))
  apply inj T dim
  funext i
  fin_cases i <;> simp [phi,e₁,e₂,e₃]

def frame (dim : finrank K V=3) (hδ : δ≠0) : V ≃ₗ[K] Vec K :=
  LinearEquiv.ofBijective (changeMap T s t δ) ⟨change_inj T s t δ dim hδ,
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (by simp [Vec,dim])).mp (change_inj T s t δ dim hδ)⟩

theorem frame_apply (x : V) : frame T s t δ dim hδ x=
    ![(T.d x-s*T.b x-t*T.a x)/δ,T.a x,T.b x] :=
  change_apply T s t δ x

theorem left_frame {x : V} (ha : T.a x=0) (hb : T.b x≠0) :
    Rel ![(PG.left T x-s)/δ,0,1] (frame T s t δ dim hδ x) := by
  apply Rel.symm
  refine ⟨T.b x,hb,?_⟩
  rw [frame_apply]
  funext i
  fin_cases i <;> simp [ha,PG.left]
  field_simp

theorem right_frame {x : V} (ha : T.a x≠0) (hb : T.b x=0) :
    Rel ![(PG.right T x-t)/δ,1,0] (frame T s t δ dim hδ x) := by
  apply Rel.symm
  refine ⟨T.a x,ha,?_⟩
  rw [frame_apply]
  funext i
  fin_cases i <;> simp [hb,PG.right]
  field_simp

end Turaudit.Vectors
