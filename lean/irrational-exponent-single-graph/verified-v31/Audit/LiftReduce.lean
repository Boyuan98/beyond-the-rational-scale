module

public import Audit.LiftRepresent

/-! Lift names through one root chosen for the whole scene. Every equality of bounded polynomial presentations can be tested without assuming irreducibility of the named modulus. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.LiftNames
open Finset Polynomial Local PolyName
open scoped Classical
variable {R E : Type} [Field R] [Field E] [Algebra R E] (B : PowerBasis R E)
    {d : ℕ} {p q : R[X]}
variable {Ω : Type*} {Γ : Set (Ω → Prop)}
    {K : Ω → Type} [∀ ω, Field (K ω)] [∀ ω, IsAlgClosed (K ω)]
    {θ : ∀ ω, R → K ω} (g : Fields Γ θ) (hd : B.dim≤d)

def value {F : Type} [Field F] (φ : R → F) (p : R[X]) :=
  (via φ p).eval (root (via φ (minpoly R B.gen)))

def lift {F : Type} [Field F] (φ : R → F) (x : E) := value B φ (rep B x)

def cost (d : ℕ) := 2+mulCost d+(1+(d+1)*1)

include g

theorem equation :
    Witness Γ 2 (fun ω => value B (θ ω) (minpoly R B.gen)=0) := by
  apply (degree g (minpoly.monic B.isIntegral_gen)).map
  intro ω h
  rw [B.natDegree_minpoly] at h
  exact root_eq _ (h.trans_ne B.dim_ne_zero)

include hd

theorem reduce (hp : p.natDegree≤d) (hq : q.natDegree≤d)
    (he : aeval B.gen p=aeval B.gen q) :
    Witness Γ (cost d) (fun ω => value B (θ ω) p=value B (θ ω) q) := by
  obtain ⟨s,hs,rfl⟩ := mod_eq B hp hq he
  have h₁ : (minpoly R B.gen).natDegree≤d := B.natDegree_minpoly.trans_le hd
  have hm : (minpoly R B.gen*s).natDegree≤d := by
    have hr := natDegree_sub_le (q+minpoly R B.gen*s) q
    rw [add_sub_cancel_left] at hr
    exact hr.trans (max_le hp hq)
  apply (((equation B g).both (PolyName.mul g h₁ hs)).both (PolyName.add g hq hm)).map
  intro ω h
  unfold value at *
  rw [h.2,eval_add,h.1.2,eval_mul,h.1.1,zero_mul,add_zero]

end Turaudit.LiftNames
