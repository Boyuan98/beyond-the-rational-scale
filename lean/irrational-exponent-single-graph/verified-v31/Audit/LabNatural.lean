module

public import Audit.LabRoots

/-! The model uses ordinary integer digits below the prime characteristic. Two modular cancellations suffice to recover all three indices. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.LabBuilder
open Finset Module Readout
open scoped Classical
variable {F L : Type} [Field F] [Field L] [Algebra F L]
    {k s d₀ p : ℕ}

theorem cast_inj [CharP L p] {a b : ℕ} (ha : a<p) (hb : b<p) (h : (a:L)=b) : a=b := by
  have e := (CharP.natCast_eq_natCast L p).mp h
  unfold Nat.ModEq at e
  rwa [Nat.mod_eq_of_lt ha,Nat.mod_eq_of_lt hb] at e

theorem digit_lt {B a b c : ℕ} (ha : a<s) (hb : b<s) (hc : c<B) :
    a+s*b+c*s^2<B*s^2 := by
  calc
    _ < s+s*b+c*s^2 := by omega
    _ = s*(b+1)+c*s^2 := by ring
    _ ≤ s*s+c*s^2 := Nat.add_le_add_right (Nat.mul_le_mul_left s hb) _
    _ = (c+1)*s^2 := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ hc

theorem digits {a b c x y z : ℕ} (ha : a<s) (hb : b<s) (hx : x<s) (hy : y<s)
    (h : a+s*b+c*s^2=x+s*y+z*s^2) : a=x ∧ b=y ∧ c=z := by
  have hs : 0<s := Nat.zero_lt_of_lt ha
  have he : a+s*(b+s*c)=x+s*(y+s*z) := by
    convert h using 1 <;> ring
  have ha' := congrArg (· % s) he
  simp only [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt ha,Nat.mod_eq_of_lt hx] at ha'
  subst x
  have hh := Nat.eq_of_mul_eq_mul_left hs (Nat.add_left_cancel he)
  have hb' := congrArg (· % s) hh
  simp only [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hb,Nat.mod_eq_of_lt hy] at hb'
  subst y
  exact ⟨rfl,rfl,Nat.eq_of_mul_eq_mul_left hs (Nat.add_left_cancel hh)⟩

theorem cast_ne [CharP L p] {a : ℕ} (ha : 0<a) (hb : a<p) : (a:L)≠0 := by
  intro he
  exact ha.ne' (cast_inj (L:=L) hb (ha.trans hb) (by rw [he,Nat.cast_zero]))

variable (A : Seed k s d₀ p F L)

include A in
theorem Seed.s_ne [CharP F p] : (finrank F L:F)≠0 := by
  rw [←A.dim]
  exact cast_ne (by have := A.big;omega) (by have := A.large_p;omega)

theorem Seed.last : A.index A.a0⁻¹+1=(s:L) := by
  let i : Fin s := ⟨s-1,by have := A.big;omega⟩
  have hi : i.val+1=s := by change s-1+1=s;have := A.big;omega
  have hh : A.muL i=A.a0⁻¹ := by
    apply mul_right_cancel₀ A.ai
    rw [A.pow,←pow_succ,hi,inv_mul_cancel₀ A.ai]
    exact (congrArg (fun n => A.a0^n) A.order.symm).trans (pow_orderOf_eq_one A.a0)
  rw [←hh,A.read,←Nat.cast_succ,Nat.succ_eq_add_one,hi]

end Turaudit.LabBuilder
