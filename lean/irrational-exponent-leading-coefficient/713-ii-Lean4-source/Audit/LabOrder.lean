module

public import Audit.LabNatural

/-! Index rules, characteristic-safe packing and detection of small indices in an actual model. These are consequences of the cyclic parametrization and the explicit prime cut-off. -/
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

theorem Seed.step (y : L) (hy : Eigen A.aut y) (hn : y≠A.a0⁻¹) :
    A.index (A.a0*y)=A.index y+1 := by
  obtain ⟨i,rfl⟩ := A.covers hy
  have hs : i.val+1<s := by
    by_contra! he
    have hh : i.val+1=s := by omega
    apply hn
    apply mul_right_cancel₀ A.ai
    rw [A.pow,←pow_succ,hh,inv_mul_cancel₀ A.ai]
    exact (congrArg (fun n => A.a0^n) A.order.symm).trans (pow_orderOf_eq_one A.a0)
  have he : A.a0*A.muL i=A.muL ⟨i.val+1,hs⟩ := by
    rw [A.pow,A.pow]
    exact (pow_succ' _ _).symm
  rw [he,A.read,A.read]
  exact Nat.cast_succ _

omit [Fintype F] [Fintype L] in
theorem Seed.digit (i j : Fin s) (c : ℕ) :
    Readout.digit A.index A.a0 (A.muL i) (A.muL j) c =
      ((i.val+s*j.val+c*s^2:ℕ):L) := by
  rw [Readout.digit,A.read,A.read,A.last]
  push_cast
  rfl

variable [CharP L p]

theorem Seed.packing {x y z w : L} {a c : Fin (Readout.bound k)}
    (hx : Eigen A.aut x) (hy : Eigen A.aut y) (hz : Eigen A.aut z) (hw : Eigen A.aut w)
    (he : Readout.digit A.index A.a0 x y a=Readout.digit A.index A.a0 z w c) :
    x=z ∧ y=w ∧ a=c := by
  obtain ⟨i,rfl⟩ := A.covers hx
  obtain ⟨j,rfl⟩ := A.covers hy
  obtain ⟨u,rfl⟩ := A.covers hz
  obtain ⟨v,rfl⟩ := A.covers hw
  rw [A.digit,A.digit] at he
  have hd := cast_inj ((digit_lt i.isLt j.isLt a.isLt).trans_le A.large)
    ((digit_lt u.isLt v.isLt c.isLt).trans_le A.large) he
  obtain ⟨hi,hj,hc⟩ := digits i.isLt j.isLt u.isLt v.isLt hd
  exact ⟨congrArg A.muL (Fin.ext hi),congrArg A.muL (Fin.ext hj),Fin.ext hc⟩

omit [Fintype F] [Fintype L] [CharP L p] in
theorem Seed.pell_read :
    pellEq k (A.index (A.muL ⟨d₀,A.hi⟩)) (A.index A.a0⁻¹+1) := by
  rw [A.read,A.last]
  have he := congrArg (Nat.cast : ℕ → L) A.pell
  push_cast at he
  exact he

omit [Fintype F] [Fintype L] in
theorem Seed.low (a : Fin s) (hn : A.muL a≠A.muL ⟨d₀,A.hi⟩)
    (he : A.index (A.muL a)+A.index (A.muL ⟨d₀,A.hi⟩ / A.muL a)=A.index (A.muL ⟨d₀,A.hi⟩)) :
    a.val<d₀ := by
  let z := A.muL ⟨d₀,A.hi⟩ / A.muL a
  let i := A.which z
  have hv : ((a.val+i.val:ℕ):L)=(d₀:L) := by
    rw [A.read,A.read] at he
    rw [Nat.cast_add]
    exact he
  have hp := A.large_p
  have hd := A.hi
  have h₁ : a.val+i.val=d₀ := cast_inj (p:=p) (by omega) (by omega) hv
  have h₂ : a.val≠d₀ := fun e => hn (congrArg A.muL (Fin.ext e))
  omega

end Turaudit.LabBuilder
