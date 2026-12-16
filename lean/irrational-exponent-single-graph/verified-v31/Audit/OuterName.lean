module

public import Audit.OuterOrbit
public import Audit.LocalSums

/-! A fixed element gets an inner field name in each assignment. The arbitrary value on an unsuccessful assignment is never used on a required element without its own fixedness test. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Outer
open Finset Module PlaneField PlaneModel Local
open scoped Classical
variable {k : ℕ} {R : Type} [Field R] {τ : R ≃+* R} 
    {Ω : Type*} {Γ : Set (Ω → Prop)} {T : Ω → Tower k} {ψ : ∀ ω, R → (T ω).K}

structure Phase (Γ : Set (Ω → Prop)) (T : Ω → Tower k)
    (ψ : ∀ ω, R → (T ω).K) (τ : R ≃+* R) : Prop where
  fields : Fields Γ (K:=fun ω => (T ω).K) ψ
  track : ∀ x, Tracks Γ (K:=fun ω => (T ω).K) ψ (fun ω => rot (T ω)) 1 x (τ x)

def pull (T : Tower k) (x : T.K) :=
  if h : ∃ a, algebraMap T.a.L T.K a=x then h.choose else 0

def name (T : Ω → Tower k) (ψ : ∀ ω, R → (T ω).K)
    (τ : R ≃+* R) (ω : Ω) (y : fix τ) := pull (T ω) (ψ ω y.val)

variable (g : Phase Γ T ψ τ)
include g

theorem Phase.name_eq (x : fix τ) :
    Witness Γ 1 (fun ω => algebraMap (T ω).a.L (T ω).K (name T ψ τ ω x)=ψ ω x.val) := by
  apply Witness.map (g.track x.val)
  intro ω h
  have hx : τ x.val=x.val := x.property
  rw [hx] at h
  have he := fixed (T ω) _ h
  rw [name,pull,dite_eq_left he]
  exact he.choose_spec

end Turaudit.Outer
