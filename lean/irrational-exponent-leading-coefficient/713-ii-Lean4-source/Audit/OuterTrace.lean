module

public import Audit.OuterName

/-! Individual iterates and the sum of all k iterates of each trace transfer to the assigned model, with an explicit cost. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Outer
open Finset Module PlaneField PlaneModel Local
open scoped Classical
variable {k : ℕ} {R : Type} [Field R] {τ : R ≃+* R} 
    {Ω : Type*} {Γ : Set (Ω → Prop)} {T : Ω → Tower k} {ψ : ∀ ω, R → (T ω).K}
variable (g : Phase Γ T ψ τ)
include g

theorem Phase.orbit_eq (x : R) :
    Witness Γ (1+k+k*k) (fun ω => ψ ω (orbit k τ x)=orbit k (rot (T ω)) (ψ ω x)) := by
  have hu : ∀ i : Fin k, Witness Γ k (fun ω =>
      ψ ω ((τ^i.val) x)=(rot (T ω)^i.val) (ψ ω x)) :=
    fun i => (Local.iterate g.track x i.val).weaken i.isLt.le
  have hs := g.fields.sum univ (fun i : Fin k => (τ^i.val) x)
  have h := hs.both (Witness.each hu)
  rw [card_univ,Fintype.card_fin] at h
  apply h.map
  intro ω hw
  exact hw.1.trans (sum_congr rfl (fun i _ => hw.2 i))

variable [Fintype R]

theorem Phase.trace_eq (hd : finrank (fix τ) R=k) (x : R) :
    Witness Γ (1+(1+k+k*k)) (fun ω =>
      name T ψ τ ω (Algebra.trace (fix τ) R x) =
      Algebra.trace (T ω).a.L (T ω).K (ψ ω x)) := by
  apply ((g.name_eq (Algebra.trace (fix τ) R x)).both (g.orbit_eq x)).map
  intro ω h
  apply (algebraMap (T ω).a.L (T ω).K).injective
  rw [h.1,trace_model,←h.2]
  exact congrArg (ψ ω) (trace (over_fix_base τ) hd x)

end Turaudit.Outer
