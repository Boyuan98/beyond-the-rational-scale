module

public import Audit.LabOrder

/-! Build the two special elements by prescribing all their trace coordinates. The geometric projection formula also supplies the model regularity test and every index readout. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.LabBuilder
open Finset Module Readout
open scoped Classical
variable {F L : Type} [Field F] [Field L] [Algebra F L]
    {k s d₀ p : ℕ}
variable (A : Seed k s d₀ p F L)
variable [Fintype F] [Fintype L]
variable [CharP F p]

theorem Seed.bijective : Function.Bijective (Trace.coord F A.vec) :=
  ⟨Trace.coordinates_inj A.dim A.s_ne A.injective A.mu_ne A.vec_ne A.space,
    Trace.all_coordinates A.s_ne A.injective A.mu_ne A.vec_ne A.space⟩

theorem Seed.projection (i : Fin s) (x v : L) :
    Proj A.aut (A.muL i) x v ↔
      v=A.vec i * algebraMap F L (Trace.coord F A.vec x i) :=
  Trace.project A.base A.s_ne (A.mu_ne i) (A.vec_ne i) (A.space i) x v

theorem Seed.trace (x v : L) :
    Proj A.aut 1 x v ↔ v=algebraMap F L (Trace.meanTrace F x) := by
  have he : A.σ 1=algebraMap F L 1*1 := by simp
  have hp := Trace.project A.base A.s_ne one_ne_zero one_ne_zero he x v
  rw [map_one,div_one] at hp
  exact hp.trans (by rw [one_mul])

theorem Seed.regular : ¬ ∃ y, A.aut y-y=1 := by
  intro h
  have he : Trace.meanTrace F (1:L)=0 := (Trace.mean_zero_iff A.base A.s_ne 1).mpr h
  have h₁ := Trace.mean_base A.s_ne (1:F)
  rw [map_one,he] at h₁
  exact zero_ne_one h₁

structure Pins (A : Seed k s d₀ p F L) where
  a : L
  w : L
  first : ∀ i, Trace.coord F A.vec a i=1
  second : ∀ i, Trace.coord F A.vec w i=((i:ℕ):F)

def Seed.pins : Pins A :=
  let ha := A.bijective.2 (fun _ => 1)
  let hw := A.bijective.2 (fun i => ((i:ℕ):F))
  ⟨ha.choose,hw.choose,congrFun ha.choose_spec,congrFun hw.choose_spec⟩

variable {A} (B : Pins A)

def Pins.header : Header L := ⟨A.a0,A.z,B.a,B.w,A.muL ⟨d₀,A.hi⟩⟩

theorem Pins.active (y : L) (hy : Eigen A.aut y) : ¬Proj A.aut y B.a 0 := by
  obtain ⟨i,rfl⟩ := A.covers hy
  rw [A.projection,B.first,map_one,mul_one]
  exact (A.vec_ne i).symm

theorem Pins.value (y a : L) (hy : Eigen A.aut y)
    (h : Index A.aut B.header y a) : a=A.index y := by
  obtain ⟨i,rfl⟩ := A.covers hy
  obtain ⟨z,w,hz,hw,_,he⟩ := h
  rw [A.projection,show B.header.a=B.a from rfl,B.first,map_one,mul_one] at hz
  rw [A.projection,show B.header.w=B.w from rfl,B.second,map_natCast] at hw
  rw [A.read]
  apply mul_left_cancel₀ (A.vec_ne i)
  rw [←hw,he,hz]

end Turaudit.LabBuilder
