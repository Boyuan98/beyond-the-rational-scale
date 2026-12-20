module

public import Audit.PickCubic
public import Audit.StepFinish

/-! Supply of incidences and choices before any paired steps or colours have been constructed. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Pick
open Finset SimpleGraph Cubic Rect Steps High Pairing Filter PowScale Real Topology
open scoped Classical
variable {X : ℕ → Type*} [∀ i, Fintype (X i)] {b : Base}
    {D : ∀ i, Board (X i) (X i)} {Γ : ∀ i, Finset (Square (X i))}
    {L : ∀ i, X i → X i → Finset (X i × X i)} {S : ∀ i, Finset (Step (X i))}
    {B g K P d w : ℕ → ℕ} {r s κ e G t a : ℝ}
variable {E Y : ℕ → Type*} [∀ i, Fintype (E i)] [∀ i, Fintype (Y i)] {n m R : ℕ → ℕ}
    {hn : ∀ i, R0.Legal (n i)} {F : ∀ i, E i → Y i → Prop}
    {J : ∀ i, SimpleGraph (X i)}
variable {A : ∀ i, Finset (X i × X i)} {q : ℕ → ℕ}

structure Selected (b : Base) (D : ∀ i, Board (X i) (X i)) (Γ : ∀ i, Finset (Square (X i)))
    (L : ∀ i, X i → X i → Finset (X i × X i)) (B g : ℕ → ℕ) (r s κ e G : ℝ)
    (A : ∀ i, Finset (X i × X i)) (q : ℕ → ℕ) : Prop extends Initial b D Γ L B g r s κ e G where
  menus : ∀ᶠ i in atTop, Menus (D i) (Γ i) (L i) (B i) (g i) (A i) (q i)
  many : LowerRate b q (1+κ+e)
  active : LowerRate b (fun i => (A i).card) (3-e)

theorem budgets (h : Selected b D Γ L B g r s κ e G A q)
    (hv : Physical hn F J D b m R) :
    ∀ᶠ i in atTop, Budget (D i) (blockSize hn F i) (g i) (q i) := by
  have hw := (Large.step_margins h.range 0).1
  have hx := h.d.sum h.p h.range.r1 (h.range.sr.trans h.range.r1)
  have hb : UpperRate b (blockSize hn F) 0 :=
    (show UpperRate b (fun i => 4*blockSize hn F i+2) 0 from ⟨hv.blocks⟩).sub
      (Eventually.of_forall fun i => by omega)
  have hc := ((fixedUpper b 8).mul hb).mul hx
  have hg := h.deg.mul ((fixedUpper b 4).mul hb)
  have hf := ((fixedUpper b 2).mul hx).sum hg (d:=1) (by linarith)
    (by linarith only [h.range.g1])
  filter_upwards [((fixedUpper b 2).mul h.u).lt h.many (by linarith),
    hc.lt h.many (by linarith),((fixedUpper b 96).mul hf).lt h.many (by linarith)] with i h₁ h₂ h₃
  exact ⟨h₁.le,h₂,h₃.le⟩

theorem supply (h : Selected b D Γ L B g r s κ e G A q) (hv : Physical hn F J D b m R) :
    LowerRate b (fun i => (pool (hn i) (J i) (4*blockSize hn F i) (L i) (A i)).card)
      (Large.steps κ e) := by
  apply ((h.active.mul (h.many.pow 3)).relax
    (show Large.steps κ e ≤ 3-e+(3:ℕ)*(1+κ+e) from by
      push_cast;exact (Large.step_margins h.range 0).2.1.le)).charge (j:=32)
  filter_upwards [hv.valid,h.menus,budgets h hv] with i hi h₁ h₂
  exact pool_count hi.1.some hi.2.2.2.1 h₁ hi.2.2.1 h₂

end Turaudit.Pick
