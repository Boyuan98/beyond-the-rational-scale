module

public import Audit.OuterDisplay

/-! The order of the selected automorphism is forced by the genuine slopes. The order hypothesis need not be supplied by the selection step. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Outer
open Finset Module PlaneField PlaneModel Local
open scoped Classical
variable {k : ℕ} {R : Type} [Field R] {τ : R ≃+* R} 
    {Ω : Type*} {Γ : Set (Ω → Prop)} {T : Ω → Tower k} {ψ : ∀ ω, R → (T ω).K}
variable {J : Type} [Fintype R]

theorem rot_order (T : Tower k) : rot T^k=1 := by
  have he := T.dim.symm.trans (degree_of_fixed (fixed T))
  let ι : (T.K ≃ₐ[T.a.L] T.K) →* (T.K ≃+* T.K) :=
    ⟨⟨AlgEquiv.toRingEquiv,rfl⟩,fun _ _ => rfl⟩
  change ι (frob T)^k=1
  have hpow := (congrArg (fun i : ℕ => (frob T)^i) he).trans (pow_orderOf_eq_one _)
  rw [←map_pow,hpow,map_one]

def budget (k : ℕ) := Inner.budget k * cost k+k+2

variable (g : Phase Γ T ψ τ) (hc : Cons Γ (budget k))
include g hc

omit [Fintype R] in
theorem Phase.period : τ^k=1 := by
  ext x
  change (τ^k) x=x
  apply g.fields.reflect hc (u:=k)
  · apply (Local.iterate g.track x k).map
    intro ω hw
    rw [hw,rot_order]
    rfl
  unfold budget
  omega

omit [Fintype R] in
theorem Phase.outside (P : Family R J) (hP : P.Valid Γ T ψ) :
    ∃ x, τ x≠x := by
  let x := (P.pair P.base).1
  refine ⟨x,fun hx => ?_⟩
  obtain ⟨ω,hs,ht⟩ := ((hP P.base).both (g.name_eq ⟨x,hx⟩)).realize hc
    (by unfold budget;omega)
  exact ((T ω).decode hs).1 _ ht

theorem Phase.dim (hk : k.Prime) (P : Family R J) (hP : P.Valid Γ T ψ) :
    finrank (fix τ) R=k :=
  (outer_size hk τ (g.period hc) (g.outside hc P hP)).1

end Turaudit.Outer
