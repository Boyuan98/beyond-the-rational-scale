module

public import Audit.VectorReps
public import Audit.Affine

/-! Affine points and nonvertical lines in homogeneous coordinates. Projective equivalence fixes the normalising scalar separately for points and lines. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.PlaneModel
open Finset Module Vectors Matrix SimpleGraph
open scoped Classical
variable {K : Type} [Field K]

def point (x : K × K) : Vec K := ![x.1,x.2,1]
def row (l : K × K) : Vec K := ![l.1,-1,l.2]

theorem point_ne (x : K × K) : point x≠0 :=
  fun h => one_ne_zero (congrFun h 2)

theorem row_ne (l : K × K) : row l≠0 :=
  fun h => neg_ne_zero.mpr one_ne_zero (congrFun h 1)

theorem point_eq {x y : K × K} (h : Rel (point x) (point y)) : x=y := by
  obtain ⟨s,_,he⟩ := h
  have h₁ : (1:K)=s*1 := congrFun he 2
  rw [mul_one] at h₁
  rw [←h₁,one_smul] at he
  exact Prod.ext (congrFun he 0) (congrFun he 1)

theorem row_eq {l j : K × K} (h : Rel (row l) (row j)) : l=j := by
  obtain ⟨s,_,he⟩ := h
  have h₁ : (-1:K)=s*(-1) := congrFun he 1
  rw [mul_neg,mul_one,neg_inj] at h₁
  rw [←h₁,one_smul] at he
  exact Prod.ext (congrFun he 0) (congrFun he 2)

theorem affine_inc (x l : K × K) : row l ⬝ᵥ point x=0 ↔ Affine.On x l := by
  simp [row,point,dotProduct,Fin.sum_univ_succ,Affine.On]
  constructor <;> intro h <;> linear_combination -h

theorem points (P : Finset (K × K)) : Faithful (fun x : ↥P => point x.val) :=
  ⟨fun _ => point_ne _,fun _ _ h => Subtype.ext (point_eq h)⟩

theorem rows (L : Finset (K × K)) : Faithful (fun l : ↥L => row l.val) :=
  ⟨fun _ => row_ne _,fun _ _ h => Subtype.ext (row_eq h)⟩

end Turaudit.PlaneModel
