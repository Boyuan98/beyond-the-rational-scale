module

public import Audit.PickWinner

/-! Derive the local-degree inequalities and the supply of safe menus from finite counts, including the loss in the chosen row class. -/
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

theorem Refined.rates (h : Winner b D Γ r s κ) (hv : Physical hn F J D b m R)
    (hh : Refined b D Γ T B g κ) :
    UpperRate b g 1 ∧ UpperRate b B (1+r) := by
  have hd : UpperRate b R 1 := ⟨hv.degrees⟩
  have hg : UpperRate b g 1 := by
    apply hd.charge (j:=2)
    filter_upwards [hv.valid,hh.regions,hh.count.pos] with i hi ht hp
    exact ht.height (card_pos.mp hp) hi.2.2.1 hi.2.2.2.2
  refine ⟨hg,(hg.mul h.d).charge (j:=2) ?_⟩
  filter_upwards [hh.regions,hh.count.pos] with i ht hp
  exact ht.size (card_pos.mp hp)

theorem selected (h : Winner b D Γ r s κ) (hv : Physical hn F J D b m R)
    (hh : Refined b D Γ T B g κ) (hb : Rate b B (1+κ+e)) (hg : Rate b g G) :
    Selected b D Γ (fun i => fan (T i)) B g r s κ e G (fun i => active (T i))
      (fun i => (B i+1)/2) := by
  have hu := Refined.rates h hv hh
  have hx : UpperRate b (fun i => Fintype.card (X i)) 2 := ⟨hv.size⟩
  have hc : LowerRate b (fun i => (active (T i)).card) (3-e) :=
    hh.count.div (hh.regions.mono (fun _ hi => hi.total)) hb.hi (by linarith)
  have ha := hc.compare ((hx.mul h.u).sub (hh.regions.mono (fun _ hi => hi.support)))
  have hd := (hc.mul hg.lo).charge (hh.regions.mono (fun _ hi => hi.charge))
  have hi := hd.compare h.incidences
  have hw : UpperRate b B (G+r) := by
    apply (hg.hi.mul h.d).charge (j:=2)
    filter_upwards [hh.regions,hh.count.pos] with i ht hp
    exact ht.size (card_pos.mp hp)
  have hr : Large.Range r s κ e G := ⟨h.sr,h.r1,h.score,h.path,by linarith,
    by linarith [hb.lo.compare hu.2],by linarith [hb.lo.compare hw],by linarith,
    hg.lo.compare hu.1⟩
  refine ⟨⟨hr,hh.regions.mono (fun _ hi => hi.menu.table),h.u,h.d,h.p,h.cycle.hi,
    hb.hi,hg.hi,h.sections,h.incidences⟩,hh.regions.mono (fun _ hi => hi.menu),?_,hc⟩
  apply hb.lo.charge (j:=2)
  exact Eventually.of_forall fun i => by omega

theorem Winner.impossible (h : Winner b D Γ r s κ) (hv : Physical hn F J D b m R)
    (hy : ∀ᶠ i in atTop, ∀ v, ∀ x ∈ (D i).N v, ∀ y ∈ (D i).N v, ¬(J i).Adj x y) :
    False := by
  obtain ⟨T,B,g,hh⟩ := h.refine hv
  obtain ⟨hg,hb⟩ := Refined.rates h hv hh
  obtain ⟨φ,hφ,G,w,hg',hb'⟩ := extract₂ hg hb (hh.regions.mono fun _ hi => hi.posg)
    (hh.regions.mono fun _ hi => hi.posB)
  have hw : Rate (b.sub hφ) (B ∘ φ) (1+κ+(w-1-κ)) := by
    rw [show 1+κ+(w-1-κ)=w by ring]
    exact hb'
  exact Pick.impossible (selected (h.subseq hφ) (hv.subseq hφ) (hh.subseq hφ) hw hg')
    (hv.subseq hφ) (hφ.tendsto_atTop.eventually hy)

end Turaudit.Pick
