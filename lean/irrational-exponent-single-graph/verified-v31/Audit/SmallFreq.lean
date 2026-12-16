module

public import Audit.SmallPairSpread
public import Audit.SmallOmit

/-! Singleton and pair frequency caps with dual support estimates. No assertion that every nonempty final fibre attains its original frequency is needed. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Small
open Finset SimpleGraph Pairing Filter PowScale Real Topology
open scoped Classical
variable {X : ℕ → Type*} [∀ i, Fintype (X i)] {b : Base}
    {L : ∀ i, Finset (Single (X i))} {D R g m : ℕ → ℕ} {r t : ℝ}
    {S P : Slot → ℕ → ℕ} {h d : Slot → ℝ} {τ : Slot → Slot}

structure Frequencies (b : Base) (L : ∀ i, Finset (Single (X i)))
    (D R g m : ℕ → ℕ) (r t : ℝ) (S P : Slot → ℕ → ℕ) (h d : Slot → ℝ) : Prop where
  physical : ∀ᶠ i in atTop, Shape (L i) (D i) ∧ Closed (L i) (m i) ∧ Cap (X i) (m i) (g i)
  sizes : ∀ᶠ i in atTop, ∀ a,
    (locations (L i) (axis a)).card ≤ R i ∧
    Few (L i) (axis a) (S a i) ∧ Few (L i) (omitAt a) (P a i)
  count : Rate b (fun i => (L i).card) t
  choices : UpperRate b D r
  rows : UpperRate b R 1
  slow : UpperRate b g 0
  one : ∀ a, UpperRate b (S a) (h a)
  two : ∀ a, UpperRate b (P a) (d a)
  points : ∀ a, UpperRate b (fun i => (locations (L i) (axis a)).card) (t-h a)
  pairs : ∀ a, UpperRate b (fun i => (locations (L i) (omitAt a)).card) (t-d a)
  high : ∀ a, r≤d a
  large : 2≤t
  pos : 0<r
  cut : r<1/3

theorem Frequencies.permute (f : Frequencies b L D R g m r t S P h d) (ht : Function.Injective τ) :
    Frequencies b (fun i => Small.permute τ (L i)) D R g m r t
      (S ∘ τ) (P ∘ τ) (h ∘ τ) (d ∘ τ) := by
  refine ⟨?_,?_,?_,f.choices,f.rows,f.slow,fun _ => f.one _,fun _ => f.two _,
    ?_,?_,fun _ => f.high _,f.large,f.pos,f.cut⟩
  · filter_upwards [f.physical] with i hi
    exact ⟨hi.1.permute ht,hi.2.1.permute ht,hi.2.2⟩
  · filter_upwards [f.sizes] with i hi
    intro a
    rw [(match_axis τ a).size]
    exact ⟨(hi _).1,(match_axis τ a).few ht (hi _).2.1,(match_omit ht a).few ht (hi _).2.2⟩
  · simp only [permute_size _ ht]
    exact f.count
  · intro a
    simp only [(match_axis τ a).size]
    exact f.points _
  · intro a
    simp only [(match_omit ht a).size]
    exact f.pairs _

theorem Frequencies.lower (f : Frequencies b L D R g m r t S P h d) (a : Slot) :
    t-1≤h a := by
  have hw : ∀ᶠ i in atTop, (L i).card ≤ R i*S a i := by
    filter_upwards [f.sizes] with i hi
    exact (hi a).2.1.size.trans (Nat.mul_le_mul_right _ (hi a).1)
  linarith only [(f.count.lo.sub hw).compare (f.rows.mul (f.one a))]

theorem Frequencies.spread (f : Frequencies b L D R g m r t S P h d) :
    d (some false)+d (some true) ≤ h none := by
  have hx : ∀ᶠ i in atTop, (L i).card^2 ≤ S none i*
      (locations (L i) (omitAt (some true))).card*(locations (L i) (omitAt (some false))).card := by
    filter_upwards [f.physical,f.sizes] with i hv hi
    exact Small.spread hv.1 (hi none).2.1
  have hh := ((f.count.lo.pow 2).sub hx).compare
    (((f.one none).mul (f.pairs (some true))).mul (f.pairs (some false)))
  push_cast at hh
  linarith only [hh]

end Turaudit.Small
