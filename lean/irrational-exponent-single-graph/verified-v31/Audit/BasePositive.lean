module

public import Audit.BaseSelect

/-! Eliminate every dyadic band with a fixed limiting common-neighbour exponent strictly between zero and one third. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Subcritical
open Finset SimpleGraph Rect Cubic CycleGroup Filter PowScale
open scoped Classical
variable {X : ℕ → Type*} [∀ i, Fintype (X i)] {b : Base}
variable {E Y : ℕ → Type*} [∀ i, Fintype (E i)] [∀ i, Fintype (Y i)] {n m R : ℕ → ℕ}
    {hn : ∀ i, R0.Legal (n i)} {F : ∀ i, E i → Y i → Prop}
    {J : ∀ i, SimpleGraph (X i)}
variable {φ : ℕ → ℕ} {H I : ∀ i, Rect.Reln (X i)} {a d j : ℕ → ℕ} {r s κ : ℝ}
variable {q p U c : ℕ → ℕ} {all : Bool} {t : ℝ}

theorem single_upper {W : Type*} [Fintype W] (L : Finset (Small.Single W)) :
    L.card ≤ Fintype.card W^4 := by
  have he : (univ : Finset (Tri W × W)).card=Fintype.card W^4 := by
    simp [Tri,pow_succ,mul_assoc]
  rw [← he]
  apply card_le_card_of_injOn (fun e => (coords e,e.w)) (fun _ _ => mem_univ _)
  exact fun _ _ _ _ ht => from_coords (Prod.mk.inj ht).1 (Prod.mk.inj ht).2

theorem Start.impossible (h : Start b J H j R) (hv : Ambient hn F J b m R)
    (hj : Rate b (wall ∘ j) r) (hr : 0<r) (hr' : r<1/3) : False := by
  obtain ⟨Z,hz,hs⟩ := h.trim hv (h.positive hv hj.lo hr hr')
  let S := fun i => (moves hn F J H j true i).filter (light (H i) (Z i))
  let nX := fun i => Fintype.card (X i)
  let p := fun i => poolCap (j i) (R i)
  have hp : ∀ᶠ i in atTop, ∃ L : Finset (Small.Single (X i)),
      Small.Raw (hn i) (J i) (4*blockSize hn F i) (wall (j i)) (R i) (Z i) L ∧
      (S i).card ≤ 2*nX i^3*L.card ∧
      (S i).card*(Small.witnesses L).card ≤ 2*(nX i*(p i)^3+1)*L.card := by
    filter_upwards [h.data,hs.pos] with i hi hh
    apply hi.fix _ hh
    intro t ht
    obtain ⟨ht,hc⟩ := mem_filter.mp ht
    exact ⟨in_batch hi.inside ht,hc⟩
  obtain ⟨L,hl⟩ := selectEventually hp
  have hc : LowerRate b (fun i => (L i).card) 2 :=
    hs.div (hl.mono fun _ hi => hi.2.1) ((fixedUpper b 2).mul (hv.size.pow 3)) (by norm_num)
  have hL := (hv.size.pow 4).sub (Eventually.of_forall fun i => single_upper (L i))
  obtain ⟨φ,hφ,t,ht⟩ := hL.extract hc.pos
  have hq := (hv.size.mul ((pool_rate hv.degrees hj.lo).pow 3)).sum (fixedUpper b 1)
    (d:=8-3*r) (by push_cast;linarith) (by linarith)
  have hw : UpperRate (b.sub hφ) (fun i => (Small.witnesses (L (φ i))).card) (t-3*r) := by
    apply ((((fixedUpper b 2).mul hq).subseq hφ).mul ht.hi).div _ (hs.subseq hφ) (by linarith)
    exact hφ.tendsto_atTop.eventually (hl.mono fun _ hi => hi.2.2)
  exact Small.impossible (L:=fun i => L (φ i)) (hv.subseq hφ)
    (hφ.tendsto_atTop.eventually (hl.mono fun _ hi => hi.1)) ht hw
    (hj.hi.subseq hφ) (hz.subseq hφ) ((hc.subseq hφ).compare ht.hi) hr hr'

end Turaudit.Subcritical
