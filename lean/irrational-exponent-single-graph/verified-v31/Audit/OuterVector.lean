module

public import Audit.OuterTrace
public import Audit.OuterFacts

/-! Read all k coordinates of an assigned affine line and then the packed slots. The number of conditions is bounded solely in terms of k. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Outer
open Finset Module PlaneField PlaneModel Local
open scoped Classical
variable {k : ℕ} {R : Type} [Field R] {τ : R ≃+* R} 
    {Ω : Type*} {Γ : Set (Ω → Prop)} {T : Ω → Tower k} {ψ : ∀ ω, R → (T ω).K}
variable [Fintype R]

def per (k : ℕ) := 1+(1+k+k*k)+(1+k+1)

variable (g : Phase Γ T ψ τ) (hd : finrank (fix τ) R=k)
include g hd

theorem Phase.coordinate (x b : R) (i : Fin k) :
    Witness Γ (per k) (fun ω =>
      name T ψ τ ω (vector ↥(fix τ) k x b i)=vector (T ω).a.L k (ψ ω x) (ψ ω b) i) := by
  have hp := (g.fields.pow x i.val).weaken (Nat.add_le_add_left i.isLt.le 1)
  apply ((g.trace_eq hd (b*x^i.val)).both (hp.both (g.fields.mul b (x^i.val)))).map
  intro ω h
  unfold vector
  rw [h.1,h.2.2,h.2.1]

theorem Phase.all (x b : R) :
    Witness Γ (k*per k) (fun ω =>
      name T ψ τ ω ∘ vector ↥(fix τ) k x b=vector (T ω).a.L k (ψ ω x) (ψ ω b)) := by
  have h := Witness.each (g.coordinate hd x b)
  rw [Fintype.card_fin] at h
  exact h.map fun _ he => funext he

end Turaudit.Outer
