module

public import Audit.ProjectScene

/-! The original three kinds of tests and two desired conclusions, stated separately. Both the frame and the recovered automorphism are chosen once before the test batch. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Project
open Finset Module PlaneModel Vectors Matrix Local
open scoped Classical
variable {k b : ℕ} {R I J : Type} [Field R] {Y : Condition k}
    {x : I → Vec R} {j : J → Vec R}
variable {Γ : Set (Scene Y R → Prop)}

def action (Y : Condition k) (τ : R ≃+* R) (x : R) (w : Scene Y R) :=
  Outer.rot w.T (w.φ x)=w.φ (τ x)

def common (Y : Condition k) (V : Vec R ≃ₗ[R] Vec R) (w : Scene Y R) :=
  Match w.φ V w.U

def Named (Γ : Set (Scene Y R → Prop)) (τ : R ≃+* R) :=
  ∀ x, Witness Γ 1 (action Y τ x)

def Unified (Y : Condition k) (x : I → Vec R) (j : J → Vec R) (n : ℕ) :=
  ∃ (Γ : Set (Scene Y R → Prop)) (τ : R ≃+* R) (V : Vec R ≃ₗ[R] Vec R),
    base Y x j ⊆ Γ ∧ Cons Γ n ∧ Named Γ τ ∧ Witness Γ 1 (common Y V)

variable (h : base Y x j ⊆ Γ)
include h

theorem point_at (i : I) : Witness Γ 1 (fun w => w.has (x i)) :=
  old (h (show (fun w => w.has (x i))∈base Y x j from ⟨.inl i,rfl⟩)) (by decide)

theorem line_at (i : J) : Witness Γ 1 (fun w => w.line (j i)) :=
  old (h (show (fun w => w.line (j i))∈base Y x j from ⟨.inr (.inl i),rfl⟩)) (by decide)

theorem field :
    Fields Γ (K:=fun w => w.T.K) (fun w => w.φ) := fun f =>
  old (h (show (fun w => f.holds w.φ)∈base Y x j from ⟨.inr (.inr f),rfl⟩)) (by decide)

theorem phase {τ : R ≃+* R} (hn : Named Γ τ) :
    Outer.Phase Γ (fun w => w.T) (fun w => w.φ) τ := ⟨field h,hn⟩

end Turaudit.Project
