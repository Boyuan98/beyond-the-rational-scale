module

public import Audit.StepRates
public import Audit.CubicPull

/-! Recover the range of the C-support exponent and the lower bound on the witness support from the two step counts. -/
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

theorem Initial.subseq {φ : ℕ → ℕ} (h : Initial b D Γ L B g r s κ e G) (hp : StrictMono φ) :
    Initial (b.sub hp) (fun i => D (φ i)) (fun i => Γ (φ i)) (fun i => L (φ i))
      (B ∘ φ) (g ∘ φ) r s κ e G :=
  ⟨h.range,hp.tendsto_atTop.eventually h.good,h.u.subseq hp,h.d.subseq hp,h.p.subseq hp,
    h.cycle.subseq hp,h.choices.subseq hp,h.deg.subseq hp,h.sections.subseq hp,h.incidences.subseq hp⟩

theorem bound_pd (h : Initial b D Γ L B g r s κ e G)
    (hc : LowerRate b (fun i => (S i).card) (Large.steps κ e))
    (ha : ∀ᶠ i in atTop, ∀ u ∈ S i, Action (L i) u)
    (hh : ∀ᶠ i in atTop, Levels (S i) (P i) (d i) (w i)) :
    UpperRate b P 1 ∧ UpperRate b d r := by
  constructor
  · apply h.u.charge (j:=2)
    filter_upwards [h.good,ha,hh,hc.pos] with i h₁ h₂ h₃ h₄
    exact witness_le h₁ h₂ h₃ (card_pos.mp h₄)
  · apply h.d.charge (j:=2)
    filter_upwards [h.good,ha,hh,hc.pos] with i h₁ h₂ h₃ h₄
    exact label_le h₁ h₂ h₃ (card_pos.mp h₄)

theorem exponents (h : Initial b D Γ L B g r s κ e G)
    (hc : LowerRate b (fun i => (S i).card) (Large.steps κ e))
    (ha : ∀ᶠ i in atTop, ∀ u ∈ S i, Action (L i) u)
    (hh : ∀ᶠ i in atTop, Levels (S i) (P i) (d i) (w i))
    (hp : Rate b P t) (hd : Rate b d (r-a)) :
    Exponents r s κ e G t a := by
  have h₁ := (bound_pd h hc ha hh).2
  have h₂ : ∀ᶠ i in atTop, (S i).card ≤ (marks (D i)).card*((B i)^2*d i) := by
    filter_upwards [h.good,ha,hh] with i h₁ h₂ h₃
    exact first_limit h₁ h₂ h₃
  have h₃ := (hc.sub h₂).compare (h.incidences.mul ((h.choices.pow 2).mul hd.hi))
  have h₄ : ∀ᶠ i in atTop, (S i).card ≤ (frames (D i)).card*(D i).u^2*P i*d i*(D i).p^2 := by
    filter_upwards [h.good,ha,hh] with i h₁ h₂ h₃
    exact second_limit h₁ h₂ h₃
  have h₅ := (hc.sub h₄).compare
    ((((h.sections.mul (h.u.pow 2)).mul hp.hi).mul hd.hi).mul (h.p.pow 2))
  push_cast at h₃ h₅
  unfold Large.steps at h₃
  exact ⟨h.range,by linarith [hd.lo.compare h₁],by linarith,Large.t_estimate (by linarith)⟩

end Turaudit.Steps
