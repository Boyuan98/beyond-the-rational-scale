module

public import Audit.StepExponent

/-! From ordinary coloured steps to the high-codegree contradiction. The assumptions contain no pairing graph, admissible reversal, or critical moment. -/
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

variable {E Y : ℕ → Type*} [∀ i, Fintype (E i)] [∀ i, Fintype (Y i)] {n m R : ℕ → ℕ}
    {hn : ∀ i, R0.Legal (n i)} {F : ∀ i, E i → Y i → Prop}
    {J : ∀ i, SimpleGraph (X i)}

structure Samples (hn : ∀ i, R0.Legal (n i)) (F : ∀ i, E i → Y i → Prop)
    (J : ∀ i, SimpleGraph (X i)) (D : ∀ i, Board (X i) (X i))
    (L : ∀ i, X i → X i → Finset (X i × X i)) (S : ∀ i, Finset (Step (X i))) (K : ℕ → ℕ) :
    Prop where
  side : ∀ᶠ i in atTop, ∀ v, ∀ x ∈ (D i).N v, ∀ y ∈ (D i).N v, ¬(J i).Adj x y
  use : ∀ᶠ i in atTop, ∀ u ∈ S i, Action (L i) u ∧ Narrow (D i) (K i) u
  paint : ∀ᶠ i in atTop, ∃ C red, ∀ u ∈ S i, Shield (hn i) (J i) (4*blockSize hn F i) C red u

omit [∀ i, Fintype (X i)] in
theorem Samples.restrict {U : ∀ i, Finset (Step (X i))} (h : Samples hn F J D L S K)
    (hu : ∀ᶠ i in atTop, U i ⊆ S i) : Samples hn F J D L U K := by
  refine ⟨h.side,?_,?_⟩
  · filter_upwards [hu,h.use] with i hi ha
    exact fun _ h => ha _ (hi h)
  · filter_upwards [hu,h.paint] with i hi ha
    obtain ⟨C,red,hc⟩ := ha
    exact ⟨C,red,fun _ h => hc _ (hi h)⟩

omit [∀ i, Fintype (X i)] in
theorem Samples.subseq {φ : ℕ → ℕ} (h : Samples hn F J D L S K) (hp : StrictMono φ) :
    Samples (fun i => hn (φ i)) (fun i => F (φ i)) (fun i => J (φ i)) (fun i => D (φ i))
      (fun i => L (φ i)) (fun i => S (φ i)) (K ∘ φ) :=
  ⟨hp.tendsto_atTop.eventually h.side,hp.tendsto_atTop.eventually h.use,
    hp.tendsto_atTop.eventually h.paint⟩

theorem leveled (h : Initial b D Γ L B g r s κ e G)
    (hv : Physical hn F J D b m R) (hs : Samples hn F J D L S K)
    (hk : UpperRate b K (Large.cap r κ e))
    (hc : LowerRate b (fun i => (S i).card) (Large.steps κ e))
    (hh : ∀ᶠ i in atTop, Levels (S i) (P i) (d i) (w i))
    (hp : Rate b P t) (hd : Rate b d (r-a)) : False := by
  let T := fun i => retained (S i)
  have hm : ∀ᶠ i in atTop, ∀ u ∈ S i, Action (L i) u :=
    hs.use.mono (fun _ hi _ hu => (hi _ hu).1)
  obtain ⟨ht,hu⟩ := paired h ⟨hv.size⟩ hk hc hs.use
  have hl : ∀ᶠ i in atTop, ∀ u ∈ T i, Legal (D i) u := by
    filter_upwards [hm,h.good] with i hi hg
    exact fun _ he => lawful hg hi (mem_filter.mp he).1
  have hr : Records J D T b r s κ e G t a := by
    refine ⟨exponents h hc hm hh hp hd,hl,hs.side,⟨Γ,L,B,h.cycle.est,h.choices.est,hu.est,?_⟩,
      ⟨fun i => raw (S i),P,d,w,⟨hp.hi.est,hp.lo.est,hd.hi.est,hd.lo.est,h.d.est,h.p.est⟩,?_⟩⟩
    · filter_upwards [hm,h.good] with i hi hg
      exact source hg hi
    · filter_upwards [hm,h.good,hh,ht] with i hi hg hh' ht'
      exact survey hg hi hh' ht'
  apply High.impossible hn F J D T hv hr h.u.est hk.est h.deg.est
  · filter_upwards [hs.use,hm,h.good] with i hi hm' hg
    exact fun _ he => ⟨costs_of_steps (fun _ hu => (hi _ hu).2) (mem_filter.mp he).1,
      oriented hg hm' (mem_filter.mp he).1⟩
  · filter_upwards [hv.valid,hl,hs.paint] with i hi hl' hp'
    obtain ⟨C,red,hp'⟩ := hp'
    rw [← hi.2.1]
    exact guarded hi.2.2.1 hl' hp'

end Turaudit.Steps
