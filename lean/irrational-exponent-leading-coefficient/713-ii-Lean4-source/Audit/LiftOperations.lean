module

public import Audit.LiftReduce

/-! An explicit test bound for extension names. Products require reductions up to twice the extension dimension. -/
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

def opCost (d : ℕ) := cost (2*d)+(1+(d+1)*1)+mulCost d+2

include g hd

theorem use_rep (x : E) (hp : p.natDegree≤2*d) (he : aeval B.gen p=x) :
    Witness Γ (cost (2*d)) (fun ω => lift B (θ ω) x=value B (θ ω) p) :=
  reduce B g (by omega : B.dim≤2*d) ((rep_lt B x).le.trans (by omega)) hp
    ((rep_eval B x).trans he.symm)

theorem base (x : R) :
    Witness Γ (opCost d) (fun ω => lift B (θ ω) (algebraMap R E x)=θ ω x) := by
  have h := use_rep B g hd (algebraMap R E x) (p:=Polynomial.C x) (by simp) (by simp)
  apply (h.both g.zero).weaken (v:=opCost d) (by unfold opCost;omega) |>.map
  intro ω hw
  rw [hw.1,value,constant _ hw.2,eval_C]

theorem add (x y : E) :
    Witness Γ (opCost d) (fun ω =>
      lift B (θ ω) (x+y)=lift B (θ ω) x+lift B (θ ω) y) := by
  have hx := (rep_lt B x).le.trans hd
  have hy := (rep_lt B y).le.trans hd
  have hr := use_rep B g hd (x+y) (p:=rep B x+rep B y)
    ((natDegree_add_le _ _).trans (by omega)) (by rw [map_add,rep_eval,rep_eval])
  apply (hr.both (PolyName.add g hx hy)).weaken (v:=opCost d) (by unfold opCost;omega) |>.map
  intro ω h
  rw [h.1,value,h.2,eval_add]
  rfl

theorem mul (x y : E) :
    Witness Γ (opCost d) (fun ω =>
      lift B (θ ω) (x*y)=lift B (θ ω) x*lift B (θ ω) y) := by
  have hx := (rep_lt B x).le.trans hd
  have hy := (rep_lt B y).le.trans hd
  have hr := use_rep B g hd (x*y) (p:=rep B x*rep B y)
    (natDegree_mul_le.trans (by omega)) (by rw [map_mul,rep_eval,rep_eval])
  apply (hr.both (PolyName.mul g hx hy)).weaken (v:=opCost d) (by unfold opCost;omega) |>.map
  intro ω h
  rw [h.1,value,h.2,eval_mul]
  rfl

end Turaudit.LiftNames
