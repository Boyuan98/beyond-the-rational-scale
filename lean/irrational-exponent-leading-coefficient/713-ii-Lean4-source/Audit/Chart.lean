module

public import Audit.Projective

/-! Coordinate forms for §7.1. Denominators are proved nonzero from
the incidences and the two uniqueness axioms of the projective plane. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.PG
open Module
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
  [FiniteDimensional K V]
  (T : Axes K V) (dim : finrank K V=3)

include dim in
theorem normalize (c : V →ₗ[K] K) (hv : c T.v = 0) (ho : c T.o ≠ 0) (hw : c T.w ≠ 0) :
    ∃ S : Axes K V, S.v = T.v ∧ S.d = T.d ∧
      (∀ x, S.a x = 0 ↔ T.a x = 0) ∧ (∀ x, S.b x = 0 ↔ T.b x = 0) ∧
      ∀ x, c x = S.a x + S.b x := by
  obtain ⟨m,n,t,h⟩ := decompose T dim c
  have ht : t = 0 := by simpa [hv,T.av,T.bv,T.dv] using (h T.v).symm
  subst t
  have hm : m ≠ 0 := by
    intro e
    exact ho (by simp [h,e,T.bo])
  have hn : n ≠ 0 := by
    intro e
    exact hw (by simp [h,e,T.aw])
  let S : Axes K V :=
    ⟨m • T.a, n • T.b, T.d, T.v, T.o, T.w,
      by simp [T.av], by simp [T.bv], T.dv,
      by simp [hm,T.ao], by simp [T.bo], T.do', by simp [T.aw], by simp [hn,T.bw]⟩
  exact ⟨S,rfl,rfl,fun x => by simp [S,hm],fun x => by simp [S,hn],
    fun x => by simp [S,h]⟩

def left (x : V) : K := T.d x/T.b x
def right (x : V) : K := T.d x/T.a x
def ratio (x : V) : K := -T.b x/T.a x

include dim in
theorem right_unique {x y : V} (hx : T.b x = 0) (hy : T.b y=0)
    (ax : T.a x ≠ 0) (ay : T.a y ≠ 0) (h : right T x = right T y) :
    x = (T.a x/T.a y) • y := by
  unfold right at h
  rw [div_eq_div_iff ax ay] at h
  apply inj T dim
  funext i
  fin_cases i
  · simp [phi,ay]
  · simp [phi,hx,hy]
  · simp only [phi,LinearMap.pi_apply]
    change T.d x = T.d ((T.a x / T.a y) • y)
    rw [map_smul,smul_eq_mul,div_mul_eq_mul_div,eq_div_iff ay,h,mul_comm]

include dim in
theorem observer (l : V →ₗ[K] K) {x y : V}
    (hx : T.a x=0) (bx : T.b x ≠ 0) (hy : T.b y=0) (ay : T.a y ≠ 0)
    (hv : l T.v ≠ 0) (lx : l x=0) (ly : l y=0) :
    ∀ z, l z=0 → T.d z = right T y * T.a z + left T x * T.b z := by
  obtain ⟨m,n,t,h⟩ := decompose T dim l
  have ht : t ≠ 0 := by
    intro e
    exact hv (by simp [h,e,T.av,T.bv])
  have hx' : n*T.b x + t*T.d x = 0 := by simpa [h,hx] using lx
  have hy' : m*T.a y + t*T.d y = 0 := by simpa [h,hy] using ly
  have hm : m = -t*right T y := by
    rw [right,← mul_div_assoc,eq_div_iff ay]
    linear_combination hy'
  have hn : n = -t*left T x := by
    rw [left,← mul_div_assoc,eq_div_iff bx]
    linear_combination hx'
  intro z hz
  rw [h,hm,hn] at hz
  apply mul_left_cancel₀ ht
  linear_combination hz

omit [FiniteDimensional K V] in
theorem addition {x y z : V} (ha : T.a z ≠ 0) (hz : T.a z + T.b z = 0)
    (h : T.d z = right T y * T.a z + left T x * T.b z) :
    right T y = left T x + right T z := by
  rw [show right T z = T.d z / T.a z from rfl,← sub_eq_iff_eq_add',eq_div_iff ha]
  linear_combination -h - left T x * hz

omit [FiniteDimensional K V] in
theorem multiplication {x y z : V} (ha : T.a z ≠ 0) (hz : T.d z = 0)
    (h : T.d z = right T y * T.a z + left T x * T.b z) :
    right T y = ratio T z * left T x := by
  rw [ratio,div_mul_eq_mul_div,eq_div_iff ha]
  linear_combination -h + hz

end Turaudit.PG
