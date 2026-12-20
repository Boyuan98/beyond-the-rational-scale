module

public import Audit.LabEntries

/-! Every selected table now meets the two local specifications used by arithmetic recovery. The tag code and the logarithmic derivative enter via projection witnesses only. -/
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
variable {A} (e : Entries A)

theorem Entries.trace_rule {x h i j l : L} (hx : x∈A.inputs) (hf : A.aut h=h)
    (hi : Proj A.aut 1 (h-x)⁻¹ i) (hj : Proj A.aut 1 (e.v x/(h-A.z)) j)
    (hl : Proj A.aut 1 (e.u x/(h-A.z)) l) : i*(1+j)=l := by
  obtain ⟨b,rfl⟩ := A.base h hf
  rw [(A.trace _ _).mp hi,(A.trace _ _).mp hj,(A.trace _ _).mp hl]
  rw [←map_one (algebraMap F L),←map_add,←map_mul,e.formula hx b]

theorem Entries.separation {x y : L} (hx : x∈A.inputs) (hy : y∈A.inputs)
    (i : Fin 3) (hn : e.tag x i≠e.tag y i) :
    ¬Proj A.aut 1 ((e.tag y i-e.tag x i)^2) 0 := by
  rw [A.trace]
  exact fun he => e.sep x hx y hy i hn
    ((algebraMap F L).injective (he.symm.trans (map_zero _).symm))

variable [CharP L p]

theorem Entries.order : OrderLaw k e.table A.index where
  regular := A.regular
  gfix := A.σ.commutes _
  gne := A.gen_ne
  zne := A.nz
  eigen := A.eig
  target := A.eigen _
  tne := A.target_ne
  active := A.pins.active
  value := A.pins.value
  start := A.one
  step := A.step
  encode := fun _ _ _ _ _ _ => A.packing
  pell := A.pell_read

theorem Entries.rows : RowLaw e.table A.index where
  next := fun _ _ => rfl
  outside := fun _ hx => A.not_fixed hx
  labels := e.inj
  separate := fun _ hx _ hy i hn => e.separation hx hy i hn
  traces := fun _ hx _ hf _ _ _ => e.trace_rule hx hf
  missing := fun _ hx _ => A.vanish hx

def Entries.lab : Lab k where
  L := L
  t := e.table
  f := A.index
  order := e.order
  rows := e.rows

theorem Entries.count : e.lab.t.S.card=Fintype.card F^(s-d₀)-1 := A.count

end Turaudit.LabBuilder
