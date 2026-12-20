module

public import Audit.SmallOmitBound
public import Audit.SmallIndexRate

/-! A fixed ordered base of lines. The only nontrivial multiplicity control is the number of distinct witnesses. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Small
open Finset SimpleGraph Pairing Filter PowScale Real Topology
open scoped Classical
variable {X : ℕ → Type*} [∀ i, Fintype (X i)] {b : Base}
    {L : ∀ i, Finset (Single (X i))} {D R g m : ℕ → ℕ} {r t : ℝ}
    {S P : Slot → ℕ → ℕ} {h d : Slot → ℝ} {τ : Slot → Slot}
variable {c : ∀ i, Class (X i)} {φ : ℕ → ℕ}

structure Fixed (b : Base) (L : ∀ i, Finset (Single (X i)))
    (D R g m : ℕ → ℕ) (r t : ℝ) : Prop where
  physical : ∀ᶠ i in atTop, Shape (L i) (D i) ∧ Closed (L i) (m i) ∧ Cap (X i) (m i) (g i)
  sizes : ∀ᶠ i in atTop, ∀ a, (locations (L i) (axis a)).card ≤ R i
  count : Rate b (fun i => (L i).card) t
  wit : UpperRate b (fun i => (witnesses (L i)).card) (t-3*r)
  choices : UpperRate b D r
  rows : UpperRate b R 1
  slow : UpperRate b g 0
  large : 2≤t
  pos : 0<r
  cut : r<1/3

theorem Fixed.subseq (h : Fixed b L D R g m r t) (hf : StrictMono φ) :
    Fixed (b.sub hf) (fun i => L (φ i)) (D ∘ φ) (R ∘ φ) (g ∘ φ) (m ∘ φ) r t :=
  ⟨hf.tendsto_atTop.eventually h.physical,hf.tendsto_atTop.eventually h.sizes,h.count.subseq hf,
    h.wit.subseq hf,h.choices.subseq hf,h.rows.subseq hf,h.slow.subseq hf,h.large,h.pos,h.cut⟩

theorem Fixed.support (f : Fixed b L D R g m r t) (a : Slot) :
    UpperRate b (fun i => (locations (L i) (omitAt a)).card) (t-r) := by
  apply ((f.wit.mul (f.choices.pow 2)).relax (by push_cast; linarith : t-3*r+(2:ℕ)*r ≤ t-r)).sub
  filter_upwards [f.physical] with i hi
  exact hi.1.charge a

theorem Fixed.hits (f : Fixed b L D R g m r t)
    (hc : ∀ i, Levels (L i) (c i)) (a : Slot)
    (hd : UpperRate b (fun i => (c i).2.2 a) (d a)) : r≤d a := by
  have hh := (Levels.rate hc f.count).lo
  have he : ∀ᶠ i in atTop, (c i).1.card ≤ (locations (L i) (omitAt a)).card*(c i).2.2 a :=
    Eventually.of_forall fun i => ((hc i).two a).cap.size.trans
      (Nat.mul_le_mul_right _ (card_le_card (loc_mono _ (hc i).inside)))
  linarith only [(hh.sub he).compare ((f.support a).mul hd)]

end Turaudit.Small
