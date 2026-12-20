module

public import Audit.RectFrames

/-! Finite inequality forcing excess four-cycles. The parameters U, X and Y are path counts and M counts surviving ordered steps. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Rect
open Finset SimpleGraph
open scoped Classical
variable {W P L : Type*} [Fintype W] [Fintype P] [Fintype L]
    {J : Reln W} {A B H D n m : ℕ} {G : SimpleGraph W}
    {hn : R0.Legal n} {r : ℝ} {I : P → L → Prop}

def Force (p e t paths H D b : ℕ) (A B : ℕ) (r : ℝ) : Prop :=
  ∃ U X Y M : ℕ,
    paths ≤ U + p*(8*b*H+2*p) + X ∧ A*X ≤ t ∧ B*Y ≤ t ∧
    U^3 ≤ 16*p^2*(M+9*((e+Y)*(H*D^3))+3*((p*H^3)*(D^2*(4*b+2)))) ∧
    (M:ℝ)^2 ≤ (p:ℝ)^6 * Low.bill H A B (4*b) r

theorem forcing (he : Glue.Edge I) (h : Inside G J)
    (hf : (Glue.final (Glue.triple (Glue.small hn)) I).Free G)
    (hH : ∀ i, deg (rev J) i ≤ H) (hD : ∀ x, deg J x ≤ D)
    (hd : D ≤ H) (hle : B ≤ A) (hpos : 1 ≤ H) (hl : n+1=2*(m+1)) (hr : 1 ≤ r)
    (hw : Pairing.Ready m (1/r) ((H:ℝ)^2)) :
    Force (order (rev J)) (edges J) (cycles J) (paths (rev J)) H D
      (Glue.avoidSize (Glue.small hn) I) A B r := by
  let b := Glue.avoidSize (Glue.small hn) I
  let S := Glue.small hn
  refine ⟨many J A b H,excess (rev J) A,excess J B,(kept S G (4*b) J A B).card,
    account _ _ _ _,?_,excess_le _ _,?_,kept_bound h hH hle hpos hl hr hw⟩
  · rw [← cycles_rev J]
    exact excess_le _ _
  · exact (record_cube he h hH hD hd hf).trans
      (Nat.mul_le_mul_left _ (discard hH hD))

end Turaudit.Rect
