module

public import Audit.QEForm
public import Audit.LocalDeterminant

/-! Integer coefficients and evaluation of any fixed polynomial cost a bounded number of named field facts. The bound is chosen before the fields or the assignments. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.QE
open Finset MvPolynomial
open scoped Classical
open Local
universe u
variable {I : Type} {Ω : Type u} {Γ : Set (Ω → Prop)}
    {R : Type} [Field R] {K : Ω → Type} [∀ ω, Field (K ω)]
    {θ : ∀ ω, R → K ω}

theorem integer (g : Fields Γ θ) (z : ℤ) :
    Witness Γ (3+2*z.natAbs) (fun ω => θ ω z=z) := by
  cases z with
  | ofNat n =>
    simpa using (g.nat n).weaken (v:=3+2*n) (by omega)
  | negSucc n =>
    apply ((g.nat (n+1)).both (g.neg (n+1))).weaken (v:=3+2*(Int.negSucc n).natAbs)
      (by simp;omega) |>.map
    intro ω hh
    rw [Int.negSucc_eq,Int.cast_neg,Int.cast_neg,Int.cast_add,Int.cast_add,
      Int.cast_natCast,Int.cast_natCast,Int.cast_one,Int.cast_one,hh.2]
    simpa using congrArg Neg.neg hh.1

def Paid (p : MvPolynomial I ℤ) (n : ℕ) :=
  ∀ {Ω : Type u} {Γ : Set (Ω → Prop)}
    {R : Type} [Field R] {K : Ω → Type} [∀ ω, Field (K ω)]
    {θ : ∀ ω, R → K ω}, Fields Γ θ → ∀ a : I → R,
    Witness Γ n (fun ω => θ ω (value a p)=value (θ ω ∘ a) p)

theorem paid (p : MvPolynomial I ℤ) : ∃ n, Paid.{u} p n := by
  induction p using MvPolynomial.induction_on with
  | C z =>
    refine ⟨3+2*z.natAbs,?_⟩
    intro Ω Γ R _ K _ θ g a
    simpa only [value_C] using integer g z
  | add p q hp hq =>
    obtain ⟨u,hu⟩ := hp
    obtain ⟨v,hv⟩ := hq
    refine ⟨u+v+1,?_⟩
    intro Ω Γ R _ K _ θ g a
    apply (((hu g a).both (hv g a)).both (g.add (value a p) (value a q))).map
    intro ω h
    rw [map_add,map_add,h.2,h.1.1,h.1.2]
  | mul_X p i hp =>
    obtain ⟨u,hu⟩ := hp
    refine ⟨u+1,?_⟩
    intro Ω Γ R _ K _ θ g a
    apply ((hu g a).both (g.mul (value a p) (a i))).map
    intro ω h
    rw [map_mul,map_mul,value_X,value_X,h.2,h.1]
    rfl

end Turaudit.QE
