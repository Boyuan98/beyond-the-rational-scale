module

public import Audit.CubicPull

/-! Host hypotheses independent of the choice of row side or dyadic band. The physical board is instantiated only after the maximizing pair of bands is fixed. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Cubic
open Finset SimpleGraph Rect Filter PowScale
open scoped Classical
variable {X : ℕ → Type*} [∀ i, Fintype (X i)] {b : Base}
variable {E Y : ℕ → Type*} [∀ i, Fintype (E i)] [∀ i, Fintype (Y i)] {n m R : ℕ → ℕ}
    {hn : ∀ i, R0.Legal (n i)} {F : ∀ i, E i → Y i → Prop}
    {J : ∀ i, SimpleGraph (X i)}
variable {φ : ℕ → ℕ} {H I : ∀ i, Reln (X i)} {a d j : ℕ → ℕ} {r s κ : ℝ}

structure Ambient (hn : ∀ i, R0.Legal (n i)) (F : ∀ i, E i → Y i → Prop)
    (J : ∀ i, SimpleGraph (X i)) (b : Base) (m R : ℕ → ℕ) : Prop where
  valid : ∀ᶠ i in atTop, Nonempty (Glue.Edge (F i)) ∧ n i+1=2*(m i+1) ∧
    (Glue.final (Glue.triple (Glue.small (hn i))) (F i)).Free (J i) ∧
    (∀ x, (J i).degree x ≤ R i)
  side : ∀ᶠ i in atTop, ∀ v x y, (J i).Adj v x → (J i).Adj v y → ¬(J i).Adj x y
  len : Darts.Length b m
  size : UpperRate b (fun i => Fintype.card (X i)) 2
  blocks : UpperRate b (fun i => 4*blockSize hn F i+2) 0
  colours : AtMost b (fun i => ((8:ℝ)^(4*blockSize hn F i+7))^2) 0
  constants : UpperRate b (fun i => bound (n i) (blockSize hn F i)) 0
  degrees : UpperRate b R 1

theorem Ambient.subseq (h : Ambient hn F J b m R) (hp : StrictMono φ) :
    Ambient (fun i => hn (φ i)) (fun i => F (φ i)) (fun i => J (φ i)) (b.sub hp)
      (m ∘ φ) (R ∘ φ) :=
  ⟨hp.tendsto_atTop.eventually h.valid,hp.tendsto_atTop.eventually h.side,
    ⟨h.len.grows.comp hp.tendsto_atTop,h.len.slow.subseq hp⟩,
    h.size.subseq hp,h.blocks.subseq hp,h.colours.subseq hp,h.constants.subseq hp,
    h.degrees.subseq hp⟩

theorem Ambient.physical (h : Ambient hn F J b m R) {D : ∀ i, Pairing.Board (X i) (X i)}
    (hi : ∀ᶠ i in atTop, Inside (J i) (tableOf (D i))) : Physical hn F J D b m R := by
  refine ⟨?_,h.len,h.size.est,h.blocks.est,h.colours,h.constants.est,h.degrees.est⟩
  filter_upwards [h.valid,hi] with i hv hx
  exact ⟨hv.1,hv.2.1,hx,hv.2.2⟩

theorem Ambient.deg (h : Ambient hn F J b m R) : ∀ᶠ i in atTop, ∀ x, (J i).degree x ≤ R i :=
  h.valid.mono fun _ hi => hi.2.2.2

end Turaudit.Cubic
