module

public import Audit.InnerRoster

/-! From assigned affine lines to the three arithmetic sorts. The local tests may involve different models. The inner field and its embedding are specific to the assigned model. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Inner
open Finset Local Readout
open scoped Classical
variable {k : ℕ} {R L J : Type} [Field R] [Field L] [Fintype J]
variable {P : Roster k R L J} {Ω : Type*} {Γ : Set (Ω → Prop)}
    {T : Ω → PlaneModel.Tower k} {ψ : ∀ ω, R → (T ω).K}
    {φ : ∀ ω, L → (T ω).a.L}

def Shows (P : Roster k R L J) (T : PlaneModel.Tower k)
    (ψ : R → T.K) (φ : L → T.a.L) (i : J) :=
  P.named ψ i∈T.lines ∧ T.read (P.named ψ i)=(P.slots i).via φ

structure Display (P : Roster k R L J) (Γ : Set (Ω → Prop))
    (T : Ω → PlaneModel.Tower k) (ψ : ∀ ω, R → (T ω).K)
    (φ : ∀ ω, L → (T ω).a.L) : Prop where
  outer : Fields Γ (K:=fun ω => (T ω).K) ψ
  inner : Fields Γ (K:=fun ω => (T ω).a.L) φ
  lines : ∀ i, Witness Γ 1 (fun ω => Shows P (T ω) (ψ ω) (φ ω) i)

variable (g : Display P Γ T ψ φ)
include g

omit [Fintype J] in
theorem Display.decode (i : J) :
    Witness Γ 1 (fun ω => (P.slots i).head.map (φ ω)=(T ω).a.t.h ∧
      φ ω (P.arg i)∈(T ω).a.t.S ∧
      (P.slots i).ent.map (φ ω)=(T ω).a.t.row (φ ω (P.arg i))) := by
  apply (g.lines i).map
  intro ω hw
  have h := ((T ω).decode hw.1).2
  rw [hw.2] at h
  exact h

theorem Display.test : Test P.data Γ (fun ω => (T ω).a) φ := by
  refine ⟨g.inner,(g.decode P.base).map (fun _ h => h.1),?_⟩
  intro x hx
  apply (g.decode (P.rep x)).map
  intro ω hw
  rw [P.chosen hx] at hw
  exact hw.2

end Turaudit.Inner
