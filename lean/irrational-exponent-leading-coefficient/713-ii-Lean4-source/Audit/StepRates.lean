module

public import Audit.StepSupports
public import Audit.StepTotals
public import Audit.RateCompare
public import Audit.RateExtract

/-! Estimate the header count, then charge the three coincidences directly to the unpaired steps. An upper estimate for the total number of steps is unnecessary here. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Steps
open Finset SimpleGraph Pairing Cubic Rect High Filter PowScale
open scoped Classical
variable {X : ℕ → Type*} [∀ i, Fintype (X i)] {b : Base}
    {D : ∀ i, Board (X i) (X i)} {Γ : ∀ i, Finset (Square (X i))}
    {L : ∀ i, X i → X i → Finset (X i × X i)} {S : ∀ i, Finset (Step (X i))}
    {B g K P d w : ℕ → ℕ} {r s κ e G t a : ℝ}

structure Initial (b : Base) (D : ∀ i, Board (X i) (X i)) (Γ : ∀ i, Finset (Square (X i)))
    (L : ∀ i, X i → X i → Finset (X i × X i)) (B g : ℕ → ℕ) (r s κ e G : ℝ) : Prop where
  range : Large.Range r s κ e G
  good : ∀ᶠ i in atTop, Cyclic (D i) (Γ i) (L i) (B i) (g i)
  u : UpperRate b (fun i => (D i).u) 1
  d : UpperRate b (fun i => (D i).d) r
  p : UpperRate b (fun i => (D i).p) s
  cycle : UpperRate b (fun i => (Γ i).card) (4+κ)
  choices : UpperRate b B (1+κ+e)
  deg : UpperRate b g G
  sections : UpperRate b (fun i => (frames (D i)).card) (4+κ+Large.loss r s-2*r)
  incidences : UpperRate b (fun i => (marks (D i)).card) (4+κ+Large.loss r s-r)

def crash {W : Type*} (D : Board W W) (K : ℕ) := D.p^2+2*K*D.p

theorem Initial.width_rate (h : Initial b D Γ L B g r s κ e G)
    (hv : UpperRate b (fun i => Fintype.card (X i)) 2) :
    UpperRate b (fun i => Steps.width (D i) (g i)) (5+G) := by
  apply ((hv.mul (h.u.pow 3)).mul h.deg).relax
  push_cast
  linarith

theorem Initial.saving (h : Initial b D Γ L B g r s κ e G)
    (hv : UpperRate b (fun i => Fintype.card (X i)) 2)
    (hk : UpperRate b K (Large.cap r κ e))
    (hc : LowerRate b (fun i => (S i).card) (Large.steps κ e)) :
    ∀ᶠ i in atTop, 2*width (D i) (g i)*crash (D i) (K i) < (S i).card := by
  obtain ⟨_,_,_,he,_,_,h₁,h₂⟩ := Large.step_margins h.range 0
  have hu := (h.p.pow 2).sum (((fixedUpper b 2).mul hk).mul h.p)
    (d:=Large.steps κ e-(5+G)-1/6) (by push_cast;linarith) (by linarith)
  exact (((fixedUpper b 2).mul (h.width_rate hv)).mul hu).lt hc (by linarith)

theorem half_arith {S Y W U C : ℕ} (hy : S^2 ≤ W*Y) (hu : Y ≤ U+S*C) (hc : 2*W*C<S) :
    Y ≤ 2*U := by
  by_contra! hh
  have he : Y < 2*(S*C) := by omega
  have h₁ := hy.trans (Nat.mul_le_mul_left W he.le)
  have h₂ := Nat.mul_lt_mul_of_pos_left hc (by omega : 0<S)
  linarith only [h₁,h₂]

theorem paired (h : Initial b D Γ L B g r s κ e G)
    (hv : UpperRate b (fun i => Fintype.card (X i)) 2)
    (hk : UpperRate b K (Large.cap r κ e))
    (hc : LowerRate b (fun i => (S i).card) (Large.steps κ e))
    (ha : ∀ᶠ i in atTop, ∀ u ∈ S i, Action (L i) u ∧ Narrow (D i) (K i) u) :
    (∀ᶠ i in atTop, (raw (S i)).card ≤ 2*(retained (S i)).card) ∧
      LowerRate b (fun i => (retained (S i)).card) (Large.pairs κ e G) := by
  have hr : ∀ᶠ i in atTop, (S i).card^2 ≤ width (D i) (g i)*(raw (S i)).card := by
    filter_upwards [h.good,ha] with i h₁ h₂
    exact raw_bound h₁ (fun _ hu => (h₂ _ hu).1)
  have hh : ∀ᶠ i in atTop, (raw (S i)).card ≤ 2*(retained (S i)).card := by
    filter_upwards [hr,h.good,ha,h.saving hv hk hc] with i hr' h₁ h₂ h₃
    exact half_arith hr' (loss (fun _ hu => lawful h₁ (fun _ ht => (h₂ _ ht).1) hu)
      (fun _ hu => (h₂ _ hu).2)) h₃
  refine ⟨hh,LowerRate.charge ?_ hh⟩
  apply (hc.pow 2).div hr (h.width_rate hv)
  push_cast
  linarith [(Large.step_margins h.range 0).2.2.2.1]

end Turaudit.Steps
