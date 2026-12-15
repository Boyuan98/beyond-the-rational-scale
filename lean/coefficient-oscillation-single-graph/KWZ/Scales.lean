import KWZ.Small
import KWZ.Large

/-!
# A fixed integer exponent grid
Write n = z^2000. Both kinds of transition fit the same finite hypotheses.
-/
namespace KWZ.Codegree
open SimpleGraph Finset Fixed Transition
open scoped Classical
noncomputable section

variable {X : Type*} [Fintype X] {G : SimpleGraph X} {z : ℝ}

structure Grid (G : SimpleGraph X) (z : ℝ) : Prop where
  free : H.Free G
  size : (Fintype.card X:ℝ) = z^2000
  large : 1000000000 < z
  cap : Cap G (z^1001)

lemma Grid.pos (h : Grid G z) : 0 < z := by linarith only [h.large]
lemma Grid.base (h : Grid G z) : 1 ≤ z := by linarith only [h.large]

lemma Grid.power {i j : ℕ} (h : Grid G z) (hij : i ≤ j) : z^i ≤ z^j :=
  pow_le_pow_right₀ h.base hij

lemma Grid.order (h : Grid G z) {i : ℕ} (hi : i < 2000) :
    57600 * z^i < Fintype.card X := by
  rw [h.size]
  apply lt_of_lt_of_le _ (h.power (show i+1 ≤ 2000 from hi))
  rw [pow_succ']
  exact mul_lt_mul_of_pos_right (by linarith only [h.large]) (pow_pos h.pos _)

lemma Grid.dim (h : Grid G z) : (Fintype.card X:ℝ)^2 ≤ (z^69)^58 := by
  rw [h.size,← pow_mul,← pow_mul]
  exact h.power (by decide)

lemma Grid.tiny (h : Grid G z) : 1000000000 * (z^69)^2 < z^139 := by
  rw [← pow_mul,show 139 = 69*2+1 by decide,pow_succ' z (69*2)]
  exact mul_lt_mul_of_pos_right h.large (pow_pos h.pos _)

lemma Grid.floor (h : Grid G z) {i : ℕ} (hi : 1 ≤ i) : z ≤ z^i := by
  simpa using h.power hi

lemma Grid.lower (h : Grid G z) : 61250 ≤ (z^286)^2 := by
  rw [← pow_mul]
  exact le_trans (by linarith only [h.large]) (h.floor (by decide))

lemma Grid.budget₁ (h : Grid G z) :
    Budget G (z^1001) (z^69) (z^139) (z^286) (z^715) (z^3427) := by
  refine ⟨h.free,h.cap,?_,h.order (by decide),h.dim,h.tiny,pow_pos h.pos _,
    one_le_pow₀ h.base,?_,?_,(pow_pos h.pos _).le⟩
  · exact le_trans (by linarith only [h.large]) (h.floor (by decide))
  · exact le_of_eq (by rw [← pow_add])
  · rw [h.size,← pow_mul,← pow_add,← pow_add,← pow_mul]

lemma Grid.budget₂ (h : Grid G z) :
    Budget G (z^1001) (z^69) (z^139) ((z^286)^2) (z^429) (z^3284) := by
  refine ⟨h.free,h.cap,?_,h.order (by decide),h.dim,h.tiny,pow_pos h.pos _,
    one_le_pow₀ h.base,?_,?_,(pow_pos h.pos _).le⟩
  · exact le_trans (by linarith only [h.large]) (h.floor (by decide))
  · exact le_of_eq (by rw [← pow_mul,← pow_add])
  · rw [h.size,← pow_mul,← pow_add,← pow_add,← pow_mul]

lemma Grid.huge (h : Grid G z) :
    ∑ p, pay (Codegree.huge G (z^286) p) (r G p) ≤ 188848 * z^3859 := by
  have hh := huge_bound h.free h.cap h.lower
  rw [h.size] at hh
  apply le_of_mul_le_mul_left _ (pow_pos (pow_pos h.pos 286) 4)
  exact hh.trans_eq (by ring)

lemma Grid.med (h : Grid G z) :
    ∑ p, pay (medium G (z^286) p) (r G p) ≤ 6 * z^3859 := by
  have hx := h.budget₂.medium_bound (le_trans (by linarith only [h.large]) (h.floor (by decide)))
  rw [h.size] at hx
  apply hx.trans
  have hp := h.pos
  have h₁ : z^139 * (z^286)⁻¹ * (z^2000 * (z^1001)^2) = z^3855 := by
    rw [mul_assoc,inv_mul_eq_div,← mul_div_assoc,div_eq_iff (pow_pos hp _).ne']
    ring
  rw [h₁, show 2*(z^286)^2 * z^3284 = 2*z^3856 by ring]
  linarith only [h.power (by decide : 3855 ≤ 3859),h.power (by decide : 3856 ≤ 3859)]

lemma Grid.tail (h : Grid G z) : Codegree.tail G (z^286) ≤ 1000000 * z^3859 := by
  apply (tail_split _ _).trans
  linarith only [h.huge,h.med,pow_pos h.pos 3859]

lemma Grid.mixed (h : Grid G z) : Codegree.mixed G (z^286) ≤ 2000000 * z^3999 := by
  apply (h.budget₁.mixed_bound (le_trans (by linarith only [h.large]) (h.floor (by decide)))).trans
  have hx := mul_le_mul_of_nonneg_left h.tail (pow_pos h.pos 139).le
  rw [show z^139 * (1000000 * z^3859) = 1000000*z^3998 by ring] at hx
  rw [show 2*(z^286)^2 * z^3427 = 2*z^3999 by ring]
  linarith only [hx,h.power (by decide : 3998 ≤ 3999),pow_pos h.pos 3999]

lemma Grid.small (h : Grid G z) : sqSmall G (z^286) ≤ 800000000*z^3999 := by
  apply (h.budget₁.small_bound (le_trans (by linarith only [h.large]) (h.floor (by decide)))).trans
  rw [show 64*(z^286)^2 * z^3427 = 64*z^3999 by ring]
  linarith only [h.mixed,pow_pos h.pos 3999]

theorem Grid.errors (h : Grid G z) : W G ≤ 1000000000*z^3999 ∧ I G ≤ 1000000000*z^3999 := by
  constructor
  · apply (W_bound G (z^286)).trans
    linarith only [h.tail,h.small,h.power (by decide : 3859 ≤ 3999),pow_pos h.pos 3999]
  · apply (I_bound G (le_trans (by linarith only [h.large]) (h.floor (by decide : 1 ≤ 286)))).trans
    linarith only [h.mixed,h.small,pow_pos h.pos 3999]

end
end KWZ.Codegree
