module

public import Audit.SmallRaw
public import Audit.Ambient
public import Audit.RateChoose

/-! The positive subcritical branch for concrete steps on a fixed frame. No hierarchy of additional frequency or walk assumptions is imposed. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Small
open Finset SimpleGraph Pairing Filter PowScale Real Topology
open scoped Classical
open Cubic Rect
variable {X : ℕ → Type*} [∀ i, Fintype (X i)] {b : Base}
variable {E Y : ℕ → Type*} [∀ i, Fintype (E i)] [∀ i, Fintype (Y i)] {n m R : ℕ → ℕ}
    {hn : ∀ i, R0.Legal (n i)} {F : ∀ i, E i → Y i → Prop}
    {J : ∀ i, SimpleGraph (X i)}
variable {φ : ℕ → ℕ} {H I : ∀ i, Rect.Reln (X i)} {a d j : ℕ → ℕ} {r s κ : ℝ}

variable {L : ∀ i, Finset (Single (X i))} {D Z : ℕ → ℕ} {t : ℝ}

theorem colourRate (hv : Ambient hn F J b m R) :
    UpperRate b (fun i => 8^(4*blockSize hn F i+7)) 0 := by
  have hc : UpperRate b (fun i => (8^(4*blockSize hn F i+7))^2) 0 :=
    ⟨by simpa only [Nat.cast_pow,Nat.cast_ofNat] using hv.colours⟩
  exact hc.sub (Eventually.of_forall fun _ => Nat.le_self_pow (by decide) _)

theorem impossible (hv : Ambient hn F J b m R)
    (hl : ∀ᶠ i in atTop, Raw (hn i) (J i) (4*blockSize hn F i) (D i) (R i) (Z i) (L i))
    (hc : Rate b (fun i => (L i).card) t)
    (hw : UpperRate b (fun i => (witnesses (L i)).card) (t-3*r))
    (hd : UpperRate b D r) (hz : UpperRate b Z 0) (ht : 2≤t) (hr : 0<r) (hu : r<1/3) :
    False := by
  have hs : ∀ᶠ i in atTop, ∃ T ⊆ L i, (L i).card ≤ Z i*cost (4*blockSize hn F i)*T.card ∧
      Shape T (D i) ∧ Closed T (m i) := by
    filter_upwards [hl,hv.valid] with i hi he
    exact hi.select he.2.1
  obtain ⟨T,hT⟩ := selectEventually hs
  obtain ⟨g,hg,hg'⟩ := caps hv.len hv.size
  apply Fixed.impossible (L:=T) (D:=D) (R:=R) (m:=m) (g:=g) (b:=b) (r:=r) (t:=t)
  refine ⟨?_,?_,⟨?_,?_⟩,?_,hd,hv.degrees,hg,ht,hr,hu⟩
  · filter_upwards [hT,hg'] with i hi hj
    exact ⟨hi.2.2.1,hi.2.2.2,hj⟩
  · filter_upwards [hl,hT] with i hi hj
    exact fun a => (card_le_card (loc_mono _ hj.1)).trans (hi.axes a)
  · exact hc.hi.sub (hT.mono fun _ h => card_le_card h.1)
  · exact hc.lo.div (hT.mono fun _ h => h.2.1) (hz.mul ((colourRate hv).pow orders.card)) (by simp)
  · exact hw.sub (hT.mono fun _ h => card_le_card (loc_mono Low.Step.w h.1))

end Turaudit.Small
