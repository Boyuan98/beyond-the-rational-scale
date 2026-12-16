module

public import Audit.ProjectRequests
public import Audit.LiftResult
public import Audit.LocalCharacteristic

/-! An explicit condition on the algebraic fibre calculations that suffices for selecting the outer automorphism. The characteristic cutoff does not depend on the requested consistency. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Project
open Finset Module PlaneModel Vectors Matrix Local
open scoped Classical
variable {k b : ℕ} {R I J : Type} [Field R] {Y : Condition k}
    {x : I → Vec R} {j : J → Vec R}
variable {Γ : Set (Scene Y R → Prop)}
variable [Fintype R] {v r n u : ℕ}

def control (v r n u b : ℕ) :=
  max (2+2*LiftSelect.threshold v r n) (LiftSelect.need v r n u b)

def High (Y : Condition k) (p : ℕ) := ∀ T P, Y T P → p<ringChar T.K

def VectorsAt (Γ : Set (Scene Y R → Prop)) (v r n u : ℕ) :=
  ∃ (A : Eliminate.Table v r n R) (B : ∀ w : Scene Y R, Eliminate.Row v w.T.K),
    ∀ y, Witness Γ u (fun w => Eliminate.Test A (B w) w.φ (Outer.rot w.T (w.φ y)) y)

theorem select [NeZero r] (hv : 0<v)
    (hg : High Y (LiftSelect.threshold v r n))
    (hs : base Y x j ⊆ Γ) (h : VectorsAt Γ v r n u)
    (hc : Cons Γ (control v r n u b)) :
    ∃ τ : R ≃+* R, Cons (Γ ∪ Set.range (action Y τ)) b := by
  obtain ⟨A,B,ha⟩ := h
  have ha₀ : 2+2*LiftSelect.threshold v r n≤control v r n u b :=
    le_max_left _ (LiftSelect.need v r n u b)
  have ha₁ : LiftSelect.need v r n u b≤control v r n u b :=
    le_max_right (2+2*LiftSelect.threshold v r n) _
  have hp := (field hs).characteristic (u:=LiftSelect.threshold v r n) hc ha₀
    (fun w => hg w.T w.P w.ok)
  let : Fact (ringChar R).Prime := ⟨CharP.char_is_prime R _⟩
  have h₁ := LiftSelect.vector (v:=v) (r:=r) (n:=n) (b:=b) (u:=u) (p:=ringChar R)
    (Γ:=Γ) (K:=fun w => w.T.K) (θ:=fun w => w.φ)
    (σ:=fun w => Outer.rot w.T) (B:=B) hv (field hs) A ha hp (hc.reduce ha₁)
  exact h₁

omit [Fintype R] in
theorem named {τ : R ≃+* R} :
    Named (Γ ∪ Set.range (action Y τ)) τ :=
  fun y => old (Or.inr ⟨y,rfl⟩) (by decide)

end Turaudit.Project
