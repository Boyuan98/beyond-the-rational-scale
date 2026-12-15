import KWZ.FourCount

/-! # Small high-codegree pairs and the mixed-error conversion -/
namespace KWZ.Codegree
open SimpleGraph Finset Transition
open scoped Classical
noncomputable section
variable {X : Type*} [Fintype X] {G : SimpleGraph X} {q : X × X} {A D b T U Z : ℝ}

def sqSmall (G : SimpleGraph X) (A : ℝ) := ∑ q, pay (small G A q) (r G q ^ 2)
def big (G : SimpleGraph X) (p : X × X) := Live p ∧ 4 ≤ r G p
def W (G : SimpleGraph X) := ∑ p, pay (big G p) (r G p)
def I (G : SimpleGraph X) :=
  ∑ q, pay (big G q) (num fun p => joined G p q ∧ r G p = 3)

lemma per_quad (hs : small G A q) :
    ∑ p, bucket (four G A) p q = count4 (flat G A q) * unit4 G A q := by
  rw [Fintype.sum_prod_type]
  simp only [bucket,four,hs,true_and,count4,sum_mul,← pay_mul,one_mul]

lemma per_small (G : SimpleGraph X) (ha : 2 ≤ A) (q : X × X) :
    pay (small G A q) (r G q ^ 2) ≤ 64 * A^2 * (∑ p, bucket (four G A) p q) +
      384 * pay (small G A q) (num (highPair G A q)) := by
  by_cases hs : small G A q
  · have hp : 0 < A := by linarith
    have hr : 0 < r G q := by linarith only [hs.2.1]
    have ht := count_plain hs.2.1
    have hc := six_cover (G := G) hs.1 A
    rw [pay_yes hs,pay_yes hs,per_quad hs,unit4]
    apply le_of_mul_le_mul_right _ (sq_pos_of_pos hr)
    have he : 64 * A^2 * (count4 (flat G A q) * (A^2*(r G q)^2)⁻¹) * (r G q)^2 =
        64 * count4 (flat G A q) := by field_simp
    rw [add_mul,he]
    linarith only [ht,hc]
  · rw [pay_no hs,pay_no hs,mul_zero,add_zero]
    exact mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _))
      (sum_nonneg fun _ _ => bucket_nn (four_sound _ _) _ _)

lemma small_high (G : SimpleGraph X) (A : ℝ) :
    (∑ q, pay (small G A q) (num (highPair G A q))) ≤ mixed G A := by
  simp only [mixed,num,pay_sum,← pay_and]
  rw [sum_comm]
  apply sum_le_sum
  intro p _
  apply sum_le_sum
  intro q _
  apply pay_mono _ zero_le_one
  rintro ⟨hs,hj,hr⟩
  exact ⟨⟨hj.1,hr⟩,(join_flip _ _ _).mp hj,hs.2.2⟩

lemma Budget.small_bound (h : Budget G D b T A U Z) (ha : 2 ≤ A) :
    sqSmall G A ≤ 64*A^2*Z + 384*mixed G A := by
  have hm := sum_le_sum (s := univ) fun q _ => per_small (G := G) ha q
  rw [sum_add_distrib,← mul_sum,← mul_sum,← total_eq] at hm
  exact hm.trans (add_le_add (mul_le_mul_of_nonneg_left (h.four_bound ha) (by positivity))
    (mul_le_mul_of_nonneg_left (small_high _ _) (by norm_num)))

lemma W_bound (G : SimpleGraph X) (A : ℝ) : W G ≤ tail G A + sqSmall G A := by
  unfold W tail sqSmall
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro p _
  have hz := pay_nonneg (large G A p) (r_nn G p)
  have ht := pay_nonneg (small G A p) (sq_nonneg (r G p))
  apply pay_test (add_nonneg hz ht)
  intro hb
  rcases lt_or_ge A (r G p) with hh|hh
  · rw [pay_yes (show large G A p from ⟨hb.1,hh⟩)]
    exact le_add_of_nonneg_right ht
  · rw [pay_yes (show small G A p from ⟨hb.1,hb.2,hh⟩)]
    exact le_add_of_nonneg_of_le hz (by nlinarith only [hb.2])

lemma I_bound (G : SimpleGraph X) (ha : 3 ≤ A) : I G ≤ mixed G A + sqSmall G A := by
  unfold I mixed sqSmall
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro p _
  have hz := pay_nonneg (large G A p) (num_nn (fun q => joined G q p ∧ r G q ≤ A))
  have ht := pay_nonneg (small G A p) (sq_nonneg (r G p))
  apply pay_test (add_nonneg hz ht)
  intro hb
  rcases lt_or_ge A (r G p) with hh|hh
  · rw [pay_yes (show large G A p from ⟨hb.1,hh⟩)]
    exact le_add_of_le_of_nonneg (num_mono fun q hq => ⟨hq.1,hq.2.le.trans ha⟩) ht
  · rw [pay_yes (show small G A p from ⟨hb.1,hb.2,hh⟩)]
    exact le_add_of_nonneg_of_le hz
      ((num_mono (fun _ hq => (join_flip _ _ _).mp hq.1)).trans (joined_le G p))

lemma tail_split (G : SimpleGraph X) (A : ℝ) :
    tail G A ≤ (∑ p, pay (huge G A p) (r G p)) + ∑ p, pay (medium G A p) (r G p) := by
  unfold tail
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro p _
  apply le_trans _ (pay_union _ _ (r_nn G p))
  apply pay_mono _ (r_nn G p)
  rintro ⟨hp,hp'⟩
  rcases lt_or_ge (A^2) (r G p) with hh|hh
  · exact Or.inl ⟨hp,hh⟩
  · exact Or.inr ⟨hp,hp',hh⟩

end
end KWZ.Codegree
