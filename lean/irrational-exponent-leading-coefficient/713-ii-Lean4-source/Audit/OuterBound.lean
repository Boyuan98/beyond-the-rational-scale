module

public import Audit.OuterOrder

/-! The entire line-count argument given the outer automorphism and the transformed line conditions. The lower thresholds for line and point counts do not appear at this stage. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Outer
open Finset Module PlaneField PlaneModel Local
open scoped Classical
variable {k : ℕ} {R : Type} [Field R] {τ : R ≃+* R} 
    {Ω : Type*} {Γ : Set (Ω → Prop)} {T : Ω → Tower k} {ψ : ∀ ω, R → (T ω).K}
variable {J : Type} [Fintype R] [Fintype J]

theorem Phase.bound (g : Phase Γ T ψ τ) (hc : Cons Γ (budget k))
    (hk : k.Prime) (hw : 118≤k) (P : Family R J) (hP : P.Valid Γ T ψ) :
    (Fintype.card J:ℝ)≤(Fintype.card R:ℝ)^(den k (xi k)/k) := by
  let : Fintype ↥(fix τ) := Fintype.ofFinite _
  have hd := g.dim hc hk P hP
  have h := g.display P hP hw hd
  apply h.bound (hc.stage (by unfold budget;omega)) hw
  rw [Module.card_eq_pow_finrank (K:=↥(fix τ)),hd]

end Turaudit.Outer
