module

public import Audit.SmallIntersect

/-! Three thresholds in the interval 0<r<1/3. The positive slack may depend on r but is independent of the host index. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Small
open Finset SimpleGraph Pairing Filter PowScale Real Topology
open scoped Classical
theorem rate_above (b : Base) {a : ℝ} (ha : 0≤a) :
    ∃ u : ℕ → ℕ, Rate b u a := by
  have hu : UpperRate b (threshold b a) a := by
    refine ⟨nat_bound fun ε he => ?_⟩
    filter_upwards [b.one] with i hi
    exact (Nat.floor_le (rpow_nonneg (zero_le_one.trans hi) _)).trans
      (rpow_le_rpow_of_exponent_le hi (le_add_of_nonneg_right he.le))
  exact ⟨_,hu.sum (fixedUpper b 1) le_rfl ha,next_lower b a⟩

structure Margins (r d k h z : ℝ) : Prop where
  r0 : 0<r
  rd : r≤d
  d1 : d≤1/2
  small : k<1/2
  kpos : r<k
  hpos : r<h
  zpos : 0<z
  screen : 2*z<d
  absorb : 1<z+2*k
  dense : 1<d+2*h
  thin : h+max (1/2) (2*r)<2*k

theorem margins {r d : ℝ} (hr : 0<r) (hr' : r<1/3) (hd : r≤d) (hd' : d≤1/2) :
    ∃ k h z, Margins r d k h z := by
  let ε := min r (1-3*r)/20
  have hp : 0<ε := div_pos (lt_min hr (by linarith)) (by norm_num)
  have he : 20*ε ≤ r := by unfold ε;linarith [min_le_left r (1-3*r)]
  have hf : 20*ε ≤ 1-3*r := by unfold ε;linarith [min_le_right r (1-3*r)]
  refine ⟨1/2-ε,(1-r)/2+3*ε,r/4,hr,hd,hd',?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals first | linarith | (rw [← max_add_add_left];apply max_lt <;> linarith)

end Turaudit.Small
