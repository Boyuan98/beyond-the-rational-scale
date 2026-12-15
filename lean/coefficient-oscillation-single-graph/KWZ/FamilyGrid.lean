import KWZ.FamilyLarge
import KWZ.Allowance
import KWZ.Degrees

/-!
# Absorbing the length dependence into a threshold
The exponents in z are independent of m, where z^2000 is the order.
-/
namespace KWZ.Family
open SimpleGraph Finset Transition Codegree
open scoped Classical
noncomputable section

variable {m : ℕ} {X : Type*} [Fintype X] {G : SimpleGraph X} {z : ℝ}

def barrier (m : ℕ) : ℝ := 1000000000*((m:ℝ)+1)^2

lemma barrier_big (m : ℕ) : 1000000000 ≤ barrier m := by
  unfold barrier
  linarith only [sq_nonneg (m:ℝ),Nat.cast_nonneg (α := ℝ) m]

structure ScaleData (m : ℕ) (G : SimpleGraph X) (z : ℝ) : Prop where
  odd : Odd m
  long : 57 ≤ m
  free : (H m).Free G
  size : (Fintype.card X:ℝ) = z^2000
  threshold : barrier m < z
  cap : Cap G (z^1001)

lemma ScaleData.large (h : ScaleData m G z) : 1000000000 < z :=
  (barrier_big m).trans_lt h.threshold

lemma ScaleData.pos (h : ScaleData m G z) : 0 < z := by linarith only [h.large]
lemma ScaleData.base (h : ScaleData m G z) : 1 ≤ z := by linarith only [h.large]

lemma ScaleData.power {i j : ℕ} (h : ScaleData m G z) (hij : i ≤ j) : z^i ≤ z^j :=
  pow_le_pow_right₀ h.base hij

lemma ScaleData.order (h : ScaleData m G z) {i : ℕ} (hi : i < 2000) :
    57600 * z^i < Fintype.card X := by
  rw [h.size]
  apply lt_of_lt_of_le _ (h.power (show i+1 ≤ 2000 from hi))
  rw [pow_succ']
  exact mul_lt_mul_of_pos_right (by linarith only [h.large]) (pow_pos h.pos _)

lemma ScaleData.dim (h : ScaleData m G z) : (Fintype.card X:ℝ)^2 ≤ (z^69)^(m+1) := by
  rw [h.size,← pow_mul,← pow_mul]
  exact h.power (by have := h.long; omega)

lemma ScaleData.tiny (h : ScaleData m G z) : ((m+1:ℕ):ℝ)^2*(4*6*4096) * (z^69)^2 < z^139 := by
  rw [← pow_mul,show 139 = 69*2+1 by decide,pow_succ' z (69*2)]
  apply mul_lt_mul_of_pos_right _ (pow_pos h.pos _)

  push_cast
  have hb := h.threshold
  unfold barrier at hb
  linarith only [hb,sq_nonneg ((m:ℝ)+1)]

lemma ScaleData.floor (h : ScaleData m G z) {i : ℕ} (hi : 1 ≤ i) : z ≤ z^i := by
  simpa using h.power hi

lemma ScaleData.lower (h : ScaleData m G z) : 2*(3*((m:ℝ)+1)+1)^2 ≤ (z^286)^2 := by
  rw [← pow_mul]
  apply le_trans _ (h.floor (by decide))
  have hb := h.threshold
  unfold barrier at hb
  linarith only [hb,Nat.cast_nonneg (α := ℝ) m,sq_nonneg (m:ℝ)]

lemma ScaleData.budget₁ (h : ScaleData m G z) :
    Allowance m G (z^1001) (z^69) (z^139) (z^286) (z^715) (z^3427) := by
  refine ⟨h.odd,h.free,h.cap,?_,h.order (by decide),h.dim,h.tiny,pow_pos h.pos _,
    one_le_pow₀ h.base,?_,?_,(pow_pos h.pos _).le⟩
  · exact le_trans (by linarith only [h.large]) (h.floor (by decide))
  · exact le_of_eq (by rw [← pow_add])
  · rw [h.size,← pow_mul,← pow_add,← pow_add,← pow_mul]

lemma ScaleData.budget₂ (h : ScaleData m G z) :
    Allowance m G (z^1001) (z^69) (z^139) ((z^286)^2) (z^429) (z^3284) := by
  refine ⟨h.odd,h.free,h.cap,?_,h.order (by decide),h.dim,h.tiny,pow_pos h.pos _,
    one_le_pow₀ h.base,?_,?_,(pow_pos h.pos _).le⟩
  · exact le_trans (by linarith only [h.large]) (h.floor (by decide))
  · exact le_of_eq (by rw [← pow_mul,← pow_add])
  · rw [h.size,← pow_mul,← pow_add,← pow_add,← pow_mul]

lemma ScaleData.huge (h : ScaleData m G z) :
    ∑ p, pay (Codegree.huge G (z^286) p) (r G p) ≤ z^3860 := by
  haveI : NeZero m := ⟨by have := h.long;omega⟩
  have hh := huge_bound h.free h.cap h.lower
  rw [h.size] at hh
  apply le_of_mul_le_mul_left _ (pow_pos (pow_pos h.pos 286) 4)
  apply hh.trans
  have hc : 8*((m:ℝ)+1)*(7*((m:ℝ)+1)+1) ≤ z := by
    have hb := h.threshold
    unfold barrier at hb
    linarith only [hb,Nat.cast_nonneg (α := ℝ) m,sq_nonneg (m:ℝ)]
  have ht := mul_le_mul_of_nonneg_right hc (pow_pos h.pos 5003).le
  linarith only [ht]

lemma ScaleData.med (h : ScaleData m G z) :
    ∑ p, pay (medium G (z^286) p) (r G p) ≤ 6 * z^3860 := by
  have hx := h.budget₂.medium_bound (le_trans (by linarith only [h.large]) (h.floor (by decide)))
  rw [h.size] at hx
  apply hx.trans
  have hp := h.pos
  have h₁ : z^139 * (z^286)⁻¹ * (z^2000 * (z^1001)^2) = z^3855 := by
    rw [mul_assoc,inv_mul_eq_div,← mul_div_assoc,div_eq_iff (pow_pos hp _).ne']
    ring
  rw [h₁, show 2*(z^286)^2 * z^3284 = 2*z^3856 by ring]
  linarith only [h.power (by decide : 3855 ≤ 3860),h.power (by decide : 3856 ≤ 3860)]

lemma ScaleData.tail (h : ScaleData m G z) : Codegree.tail G (z^286) ≤ 1000000 * z^3860 := by
  apply (tail_split _ _).trans
  linarith only [h.huge,h.med,pow_pos h.pos 3860]

lemma ScaleData.mixed (h : ScaleData m G z) : Codegree.mixed G (z^286) ≤ 2000000 * z^3999 := by
  apply (h.budget₁.mixed_bound (le_trans (by linarith only [h.large]) (h.floor (by decide)))).trans
  have hx := mul_le_mul_of_nonneg_left h.tail (pow_pos h.pos 139).le
  rw [show z^139 * (1000000 * z^3860) = 1000000*z^3999 by ring] at hx
  rw [show 2*(z^286)^2 * z^3427 = 2*z^3999 by ring]
  linarith only [hx,pow_pos h.pos 3999]

lemma ScaleData.small (h : ScaleData m G z) : sqSmall G (z^286) ≤ 800000000*z^3999 := by
  apply (h.budget₁.small_bound (le_trans (by linarith only [h.large]) (h.floor (by decide)))).trans
  rw [show 64*(z^286)^2 * z^3427 = 64*z^3999 by ring]
  linarith only [h.mixed,pow_pos h.pos 3999]

theorem ScaleData.errors (h : ScaleData m G z) : W G ≤ 1000000000*z^3999 ∧ I G ≤ 1000000000*z^3999 := by
  constructor
  · apply (W_bound G (z^286)).trans
    linarith only [h.tail,h.small,h.power (by decide : 3860 ≤ 3999),pow_pos h.pos 3999]
  · apply (I_bound G (le_trans (by linarith only [h.large]) (h.floor (by decide : 1 ≤ 286)))).trans
    linarith only [h.mixed,h.small,pow_pos h.pos 3999]

lemma ScaleData.arcs (h : ScaleData m G z) : Codegree.arcs G ≤ z^3001 := by
  apply (arcs_upper h.cap).trans
  rw [h.size,← pow_add]

theorem ScaleData.squares (h : ScaleData m G z) : Codegree.squares G ≤ 3*z^4000 + 2000000000*z^3999 := by
  have hx := squares_upper G
  rw [h.size,← pow_mul,show 2000*2=4000 by decide] at hx
  linarith only [hx,h.errors.1,h.arcs,h.power (by decide : 3001 ≤ 3999),pow_pos h.pos 3999]

theorem ScaleData.capped (h : ScaleData m G z) : Codegree.arcs G ≤ 3*z^3000 := by
  have hx := jensen G
  rw [h.size] at hx
  have hu : Codegree.squares G ≤ 5*z^4000 := by
    have ht := mul_lt_mul_of_pos_right h.large (pow_pos h.pos 3999)
    linarith only [ht,h.squares]
  have hp := h.pos
  apply (sq_le_sq₀ (arcs_nonneg G) (by positivity)).mp
  apply hx.trans
  apply (mul_le_mul_of_nonneg_left hu (pow_pos hp _).le).trans
  linarith only [pow_pos hp 6000]

end
end KWZ.Family
