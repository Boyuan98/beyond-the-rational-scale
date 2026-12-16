module

public import Audit.SmallPivot

/-! The two finite alternatives fail at the same sufficiently large index. Thresholds are chosen after fixing the codegree exponent, including values arbitrarily close to 1/3. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Small
open Finset SimpleGraph Pairing Filter PowScale Real Topology
open scoped Classical
variable {X : ℕ → Type*} [∀ i, Fintype (X i)] {b : Base}
    {L : ∀ i, Finset (Single (X i))} {D R B Y F g m K H Z : ℕ → ℕ} {r d k h z : ℝ}

theorem Pivot.impossible (p : Pivot b L D R B Y F g m r d)
    (hr : 0<r) (hr' : r<1/3) (hd : r≤d) (hd' : d≤1/2) : False := by
  obtain ⟨k,h,z,hm⟩ := margins hr hr' hd hd'
  obtain ⟨K,hk⟩ := rate_above b (hr.trans hm.kpos).le
  obtain ⟨H,hh⟩ := rate_above b (hr.trans hm.hpos).le
  obtain ⟨Z,hz⟩ := rate_above b hm.zpos.le
  have hl := p.intersections hm hk hz
  have hg := p.slow.sum (fixedUpper b 3) (d:=0) le_rfl le_rfl
  have ha := ((fixedUpper b 2).mul hg).mul p.choices
  have hu := (((fixedUpper b 8).mul hg).mul (p.pairs.pow 2)).lt
    (hz.lo.mul (hk.lo.pow 2)) (by push_cast;linarith only [hm.absorb])
  have hv := (((fixedUpper b 4).mul hg).mul (p.count.hi.mul p.degree)).lt
    (hl.mul (hh.lo.pow 2)) (by push_cast;linarith only [hm.dense])
  have hm' := (p.acrossSize.sum (p.choices.pow 2) (d:=max (1/2) (2*r))
    (hd'.trans (le_max_left _ _)) (by push_cast;exact le_max_right _ _)).sum
    p.pairs le_rfl (le_max_left _ _)
  have hw := ((((fixedUpper b 16).mul hg).mul hh.hi).mul
    ((p.rows.pow 2).mul (hm'.mul p.acrossSize))).lt (hl.mul (hk.lo.pow 2))
      (by push_cast;linarith only [hm.thin])
  suffices ∀ᶠ _ : ℕ in atTop, False from this.exists.choose_spec
  filter_upwards [p.physical,p.cards,hu,hv,hw,ha.lt hk.lo (by linarith only [hm.kpos]),
    ha.lt hh.lo (by linarith only [hm.hpos]),hk.lo.pos,hh.lo.pos] with
    i hi hc h₀ h₁ h₂ h₃ h₄ h₅ h₆
  obtain ⟨_,hc,hj,ha,hf⟩ := hc
  rcases either hi.1 hc hj ha hf h₅ h₆ hi.2.2 hi.2.1 h₃.le h₄.le h₀.le with he|he
  · exact (not_le_of_gt h₁) he
  · exact (not_le_of_gt h₂) he

end Turaudit.Small
