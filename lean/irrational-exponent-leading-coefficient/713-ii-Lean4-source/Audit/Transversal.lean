module

public import Audit.Chart

/-! A single linear proof of §11.1 in all characteristics.
It does not split according to concurrence of the base lines. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.PG
open Module
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

def adjust (c : V →ₗ[K] K) (T : V) : V →ₗ[K] V :=
  LinearMap.id + (LinearMap.toSpanSingleton K V T).comp c

theorem adjust_apply (c : V →ₗ[K] K) (T x : V) : adjust c T x = x + c x • T := rfl

theorem adjust_fixed (c : V →ₗ[K] K) (T : V) {z : V} (hc : c z = 0) :
    adjust c T z = z := by simp [adjust_apply,hc]

theorem adjust_exists (c : V →ₗ[K] K) (x y : V) (hy : c y ≠ 0) :
    ∃ T, adjust c T y = x := by
  refine ⟨(c y)⁻¹ • (x-y),?_⟩
  rw [adjust_apply,smul_smul,mul_inv_cancel₀ hy,one_smul,add_sub_cancel]

theorem advance {c : V →ₗ[K] K} {a b : K} {T x x' y y' z : V}
    (hz : c z=0) (hb : b ≠ 0) (hx : z = a • x + b • x')
    (hy : z = a • y + b • y') (h : adjust c T y=x) :
    adjust c T y'=x' := by
  have e := congrArg (adjust c T) hy
  rw [adjust_fixed c T hz,map_add,map_smul,map_smul,h] at e
  exact smul_right_injective _ hb (add_left_cancel (e.symm.trans hx))

theorem close {c : V →ₗ[K] K} {a b : K} {T x x' y y' z : V}
    (hz : c z=0) (hy : z = a • y + b • y')
    (h : adjust c T y=x) (h' : adjust c T y'=x') :
    z = a • x + b • x' := by
  have e := congrArg (adjust c T) hy
  rwa [adjust_fixed c T hz,map_add,map_smul,map_smul,h,h'] at e

variable [FiniteDimensional K V]

/-- Normalize the A-point by B and the B-point by A. The coefficients
of any point on their common transversal depend only on that point. -/
theorem transversal (dim : finrank K V=3) (a b d : V →ₗ[K] K) (x y z : V)
    (ax : a x=0) (bx : b x≠0) (ay : a y≠0) (by' : b y=0)
    (hd : d≠0) (dx : d x=0) (dy : d y=0) (dz : d z=0) :
    z=b z • ((b x)⁻¹ • x) + a z • ((a y)⁻¹ • y) := by
  have ex : ∃ u, d u ≠ 0 := by
    by_contra! he
    exact hd (LinearMap.ext he)
  obtain ⟨u,hu⟩ := ex
  let v := u - (b u/b x) • x - (a u/a y) • y
  have av : a v=0 := by simp [v,ax,ay]
  have bv : b v=0 := by simp [v,bx,by']
  have dv : d v ≠ 0 := by simp [v,dx,dy,hu]
  let R : Axes K V := ⟨a,b,d,v,y,x,av,bv,dv,ay,by',dy,ax,bx⟩
  apply inj R dim
  funext i
  fin_cases i <;> simp [phi,R,ax,bx,ay,by',dx,dy,dz]

end Turaudit.PG
