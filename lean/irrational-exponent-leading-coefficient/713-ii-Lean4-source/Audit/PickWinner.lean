module

public import Audit.PickResource

/-! Record only the asymptotic data on the complete selected group. The two additional local scales will be extracted from the surviving cycles. -/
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
variable {T : ∀ i, Finset (Square (X i))} {φ : ℕ → ℕ}

structure Winner (b : Base) (D : ∀ i, Board (X i) (X i))
    (Γ : ∀ i, Finset (Square (X i))) (r s κ : ℝ) : Prop where
  panels : ∀ᶠ i in atTop, Panel (D i) (Γ i)
  sr : s ≤ r
  r1 : r ≤ 1
  score : (1-Large.lam)/3 ≤ κ-Large.lam*s
  path : κ ≤ s
  u : UpperRate b (fun i => (D i).u) 1
  d : UpperRate b (fun i => (D i).d) r
  p : UpperRate b (fun i => (D i).p) s
  cycle : Rate b (fun i => (Γ i).card) (4+κ)
  sections : UpperRate b (fun i => (frames (D i)).card) (4+κ+Large.loss r s-2*r)
  incidences : UpperRate b (fun i => (marks (D i)).card) (4+κ+Large.loss r s-r)

theorem Winner.subseq (h : Winner b D Γ r s κ) (hp : StrictMono φ) :
    Winner (b.sub hp) (fun i => D (φ i)) (fun i => Γ (φ i)) r s κ :=
  ⟨hp.tendsto_atTop.eventually h.panels,h.sr,h.r1,h.score,h.path,
    h.u.subseq hp,h.d.subseq hp,h.p.subseq hp,h.cycle.subseq hp,
    h.sections.subseq hp,h.incidences.subseq hp⟩

structure Refined (b : Base) (D : ∀ i, Board (X i) (X i))
    (Γ T : ∀ i, Finset (Square (X i))) (B g : ℕ → ℕ) (κ : ℝ) : Prop where
  regions : ∀ᶠ i in atTop, Region (D i) (Γ i) (T i) (B i) (g i)
  count : LowerRate b (fun i => (T i).card) (4+κ)

theorem Refined.subseq (h : Refined b D Γ T B g κ) (hp : StrictMono φ) :
    Refined (b.sub hp) (fun i => D (φ i)) (fun i => Γ (φ i)) (fun i => T (φ i))
      (B ∘ φ) (g ∘ φ) κ :=
  ⟨hp.tendsto_atTop.eventually h.regions,h.count.subseq hp⟩

theorem Winner.refine (h : Winner b D Γ r s κ) (hv : Physical hn F J D b m R) :
    ∃ T : ∀ i, Finset (Square (X i)), ∃ B g : ℕ → ℕ, Refined b D Γ T B g κ := by
  have hh : ∀ᶠ i in atTop, ∃ p : Finset (Square (X i)) × ℕ × ℕ,
      Region (D i) (Γ i) p.1 p.2.1 p.2.2 ∧
      (Γ i).card ≤ 2*bins (R i)*bins (Γ i).card*p.1.card := by
    filter_upwards [h.panels,hv.valid] with i hi hv'
    obtain ⟨T,B,g,ht⟩ := region hi hv'.2.2.1 hv'.2.2.2.2
    exact ⟨(T,B,g),ht⟩
  obtain ⟨p,hp⟩ := selectEventually hh
  refine ⟨fun i => (p i).1,fun i => (p i).2.1,fun i => (p i).2.2,
    hp.mono (fun _ hi => hi.1),?_⟩
  have hd : UpperRate b R 1 := ⟨hv.degrees⟩
  exact h.cycle.lo.div (hp.mono (fun _ hi => hi.2))
    (((fixedUpper b 2).mul hd.bins).mul h.cycle.hi.bins) (by linarith)

end Turaudit.Pick
