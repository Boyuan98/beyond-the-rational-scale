module

public import Audit.LabCoordinates

/-! Count the nonzero inputs by an explicit bijection with tuples on the last s-d coordinates, with the all-zero tuple removed. They are all outside the base field. -/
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

def tail (v : Fin (s-d₀) → F) (i : Fin s) : F :=
  if h : i.val<d₀ then 0 else v ⟨i.val-d₀,by omega⟩

omit [Fintype F] [CharP F p] in
theorem tail_inj (hd : d₀<s) :
    Function.Injective (tail (F:=F) (s:=s) (d₀:=d₀)) := by
  intro u v he
  funext i
  have h := congrFun he ⟨i.val+d₀,by omega⟩
  simpa [tail] using h

def Seed.make (v : Fin (s-d₀) → F) : L := (A.bijective.2 (tail v)).choose

theorem Seed.made (v : Fin (s-d₀) → F) : Trace.coord F A.vec (A.make v)=tail v :=
  (A.bijective.2 (tail v)).choose_spec

theorem Seed.make_inj : Function.Injective A.make := by
  intro u v h
  exact tail_inj A.hi (by rw [←A.made,←A.made,h])

theorem Seed.make_zero : A.make 0=0 := by
  apply A.bijective.1
  rw [A.made]
  funext i
  simp [tail,Trace.coord]

def Seed.inputs := (univ.image A.make).erase 0

theorem Seed.count : A.inputs.card=Fintype.card F^(s-d₀)-1 := by
  have h : (0:L)∈univ.image A.make := Transport.on_image.mpr ⟨0,mem_univ _,A.make_zero⟩
  rw [Seed.inputs,card_erase_of_mem h,card_image_of_injective _ A.make_inj,
    card_univ,Fintype.card_fun,Fintype.card_fin]

theorem Seed.low_zero {x : L} (hx : x∈A.inputs) (i : Fin s) (hi : i.val<d₀) :
    Trace.coord F A.vec x i=0 := by
  obtain ⟨v,_,rfl⟩ := Transport.on_image.mp (mem_erase.mp hx).2
  rw [A.made]
  exact dite_eq_left hi

theorem Seed.outside {x : L} (hx : x∈A.inputs) (c : F) : algebraMap F L c≠x := by
  rintro rfl
  let i : Fin s := ⟨0,by have := A.lo;have := A.hi;omega⟩
  have h := A.low_zero hx i A.lo
  change Trace.meanTrace F (algebraMap F L c/A.z^0)=0 at h
  rw [pow_zero,div_one,Trace.mean_base A.s_ne] at h
  exact (mem_erase.mp hx).1 (by rw [h,map_zero])

theorem Seed.not_fixed {x : L} (hx : x∈A.inputs) : A.aut x≠x := by
  intro he
  obtain ⟨c,hc⟩ := A.base x he
  exact A.outside hx c hc

variable [CharP L p]

theorem Seed.vanish {x : L} (hx : x∈A.inputs) {y : L} (he : Eigen A.aut y)
    (hn : y≠A.muL ⟨d₀,A.hi⟩)
    (hr : A.index y+A.index (A.muL ⟨d₀,A.hi⟩/y)=A.index (A.muL ⟨d₀,A.hi⟩)) :
    Proj A.aut y x 0 := by
  obtain ⟨i,rfl⟩ := A.covers he
  rw [A.projection,A.low_zero hx i (A.low i hn hr),map_zero,mul_zero]

end Turaudit.LabBuilder
