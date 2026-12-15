import KWZ.FamilyTransition
import KWZ.Small

/-! # Length-dependent scale assumptions for both transition choices -/
namespace KWZ.Family
open SimpleGraph Finset Transition Codegree
open scoped Classical
noncomputable section
variable {m : ℕ} {X : Type*} [Fintype X] {G : SimpleGraph X} {μ : X × X → ℝ}
  {D T A α R U Z b : ℝ}

structure Allowance (m : ℕ) (G : SimpleGraph X) (D b T R U Z : ℝ) : Prop where
  odd : Odd m
  free : (H m).Free G
  cap : Cap G D
  scale : 8 ≤ T
  size : 57600*U < Fintype.card X
  dim : (Fintype.card X:ℝ)^2 ≤ b^(m+1)
  tiny : ((m+1:ℕ):ℝ)^2*(4*6*4096)*b^2 < T
  pos : 0 < b
  lower : 1 ≤ U
  factor : D ≤ R*U
  enough : (Fintype.card X:ℝ)^3 * U * T ≤ Z^2
  positive : 0 ≤ Z

lemma Allowance.total_bound {w : Weight X} (h : Allowance m G D b T R U Z)
    (hw : Shares G w μ R)
    (he : (∀ a b x, T * part w b x (port a) ≤ 8 * mass w b x) ∨
      (∀ a x, ∑ b, part w b x (port a) ≤ 8 * U)) :
    total w ≤ Z := by
  have hs := hw.limits h.cap h.factor h.lower (by linarith only [h.scale] : 0 < T) he
  exact (sq_le_sq₀ hw.total_nonneg h.positive).mp
    ((transition_bound h.odd h.free hs h.pos h.dim h.tiny (by linarith only [h.scale]) h.size).le.trans
      h.enough)

theorem Allowance.incident_bound (h : Allowance m G D b T R U Z)
    (hc : Coefficients G μ R T α) (C : X × X → Prop) :
    incidence G μ C ≤ T*α * (∑ q, pay (C q) (r G q)) + 2*R*Z := by
  apply (hc.incidence C).trans
  have hz := h.total_bound (hc.shares C) (Or.inl (hc.spread C))
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hz (mul_nonneg (by norm_num) hc.pos.le))

lemma Allowance.medium_bound (h : Allowance m G D b T (A^2) U Z) (ha : 2 ≤ A) :
    ∑ p, pay (medium G A p) (r G p) ≤
      2 * (T*A⁻¹ * ((Fintype.card X:ℝ)*D^2) + 2*A^2*Z) := by
  have hx := h.incident_bound (mid_coeff G ha h.scale) (fun _ => True)
  simp only [pay_true] at hx
  apply (medium_charge G ha).trans
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply hx.trans
  exact add_le_add (mul_le_mul_of_nonneg_left (path_cap G h.cap)
    (mul_nonneg (by linarith only [h.scale]) (inv_nonneg.mpr (by linarith)))) le_rfl

lemma Allowance.mixed_bound (h : Allowance m G D b T A U Z) (ha : 2 ≤ A) :
    mixed G A ≤ T * tail G A + 2*A^2*Z := by
  have hp : 0 < A := by linarith
  rw [mixed_eq G ha]
  apply (mul_le_mul_of_nonneg_left (h.incident_bound (low_coeff G ha h.scale)
    (large G A)) hp.le).trans
  unfold tail
  rw [mul_add,← mul_assoc A (T*A⁻¹),mul_left_comm A T,mul_inv_cancel₀ hp.ne',mul_one]
  exact le_of_eq (by ring)

lemma Allowance.four_bound (h : Allowance m G D b T A U Z) (ha : 2 ≤ A) : total (four G A) ≤ Z := by
  have hs := four_shares G ha
  apply h.total_bound hs
  right
  intro a x
  have hv := sum_le_sum (s := univ) fun y _ =>
    hs.part_union y x (fun u _ => a = u) (fun _ p => a = p.2)
  rw [sum_add_distrib,four_hit_first,four_hit_last] at hv
  unfold port
  linarith only [hv,hs.mass_le a x,h.lower]

lemma Allowance.small_bound (h : Allowance m G D b T A U Z) (ha : 2 ≤ A) :
    sqSmall G A ≤ 64*A^2*Z + 384*mixed G A := by
  have hm := sum_le_sum (s := univ) fun q _ => per_small (G := G) ha q
  rw [sum_add_distrib,← mul_sum,← mul_sum,← total_eq] at hm
  exact hm.trans (add_le_add (mul_le_mul_of_nonneg_left (h.four_bound ha) (by positivity))
    (mul_le_mul_of_nonneg_left (small_high _ _) (by norm_num)))

end
end KWZ.Family
