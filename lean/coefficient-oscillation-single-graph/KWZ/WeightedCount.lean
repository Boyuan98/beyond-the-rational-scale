import KWZ.Weighted

/-! # Summing the realizable transitions -/
namespace KWZ.Codegree
open SimpleGraph Finset Transition
open scoped Classical
noncomputable section
variable {X : Type*} [Fintype X] {G : SimpleGraph X} {μ : X × X → ℝ}
  {C : X × X → Prop} {α R T : ℝ} {w : Weight X}

def portCount (w : Weight X) (a b x : X) (q : X × X) :=
  ∑ u, ∑ z, pay (a = u ∨ a = z) (w b x u (q,z))

lemma port_eq (w : Weight X) (a b x : X) :
    part w b x (port a) = ∑ q, portCount w a b x q := by
  unfold part port portCount
  simp only [Fintype.sum_prod_type]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [sum_comm]

lemma bucket_eq (q : X × X) (b x : X) :
    bucket (weighted G μ C R T α) (b,x) q = factor G μ C R T α q b * score G μ q b x *
      choices (score G μ q b) (permissible (fun z => Stability.common G z q) b x) := by
  simp only [bucket,weighted,choices,mul_sum]

lemma port_weighted (q : X × X) (a b x : X) :
    portCount (weighted G μ C R T α) a b x q =
      factor G μ C R T α q b * score G μ q b x *
        choices (score G μ q b) (fun u z =>
          permissible (fun z => Stability.common G z q) b x u z ∧ (a=u ∨ a=z)) := by
  simp only [portCount,weighted,choices,mul_sum]
  apply sum_congr rfl
  intro u _
  apply sum_congr rfl
  intro z _
  by_cases ha : a=u ∨ a=z <;> simp [pay,ha]

variable (h : Coefficients G μ R T α)
include h

lemma Coefficients.shares (C : X × X → Prop) : Shares G (weighted G μ C R T α) μ R := by
  refine ⟨h.sound C,h.pos,h.nn,h.linear,h.square,?_⟩
  rintro ⟨b,x⟩ q
  rw [bucket_eq]
  by_cases hr : rich G μ C T α q b
  · have hm := choices_upper (h.score_nn q b) (fun z => Stability.common G z q) b x
    apply le_trans _ (le_of_eq (h.factor_eq hr x))
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hm (mul_nonneg (h.factor_nn _ _ _) (h.score_nn _ _ _))) h.pos.le
  · rw [factor,pay_no hr,zero_mul,zero_mul,mul_zero]
    exact pay_nonneg _ (h.nn _)

lemma Coefficients.kept {q : X × X} {b : X} (hr : rich G μ C T α q b) (x : X) :
    score G μ q b x ≤ 2*R*bucket (weighted G μ C R T α) (b,x) q := by
  have hm := (h.abundant hr).many b x
  have hn := mul_nonneg (h.factor_nn C q b) (h.score_nn q b x)
  have ht := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hm hn) h.pos.le
  change R * (_ * (r G q * volume G μ q b)) ≤ _ at ht
  rw [h.factor_eq hr x] at ht
  rw [bucket_eq]
  linarith only [ht]

lemma Coefficients.spread (C : X × X → Prop) (a b x : X) :
    T * part (weighted G μ C R T α) b x (port a) ≤
      8 * mass (weighted G μ C R T α) b x := by
  rw [mass_eq,port_eq,mul_sum,mul_sum]
  apply sum_le_sum
  intro q _
  have hz := bucket_nn (h.sound C) (b,x) q
  rw [port_weighted,bucket_eq]
  rw [bucket_eq] at hz
  by_cases hr : rich G μ C T α q b
  · have hm := (h.abundant hr).hit b x a
    have hn := mul_nonneg (h.factor_nn C q b) (h.score_nn q b x)
    linarith only [mul_le_mul_of_nonneg_left hm hn,hz]
  · rw [factor,pay_no hr]
    simp

lemma Coefficients.per_b (q : X × X) (b : X) :
    pay (C q) (volume G μ q b) ≤
      pay (C q ∧ Stability.common G b q) (T*α) +
        2*R*(∑ x, bucket (weighted G μ C R T α) (b,x) q) := by
  have ht : 0 ≤ T := by linarith only [h.scale]
  have hn := pay_nonneg (C q ∧ Stability.common G b q) (mul_nonneg ht h.upper.le)
  have hz := mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) h.pos.le)
    (sum_nonneg (s := univ) fun x _ => bucket_nn (h.sound C) (b,x) q)
  by_cases hc : C q
  · rw [pay_yes hc]
    by_cases hb : Stability.common G b q
    · by_cases hr : T*α ≤ volume G μ q b
      · apply le_add_of_nonneg_of_le hn
        rw [mul_sum]
        exact sum_le_sum fun x _ => h.kept (C := C) ⟨hc,hr⟩ x
      · rw [pay_yes (And.intro hc hb)]
        exact le_add_of_le_of_nonneg (le_of_not_ge hr) hz
    · apply le_trans _ (add_nonneg hn hz)
      apply sum_nonpos
      intro x _
      have he : ¬joined G (b,x) q := fun hq => hb hq.2.2.1
      rw [score,pay_no he]
  · rw [pay_no hc]
    exact add_nonneg hn hz

def incidence (G : SimpleGraph X) (μ : X × X → ℝ) (C : X × X → Prop) :=
  ∑ q, pay (C q) (∑ p, pay (joined G p q) (μ p))

lemma Coefficients.incidence (C : X × X → Prop) :
    incidence G μ C ≤ T*α * (∑ q, pay (C q) (r G q)) +
      2*R*total (weighted G μ C R T α) := by
  rw [total_eq,mul_sum,mul_sum,← sum_add_distrib]
  apply sum_le_sum
  intro q _
  have hv := sum_le_sum (s := univ) fun b _ => h.per_b (C := C) q b
  rw [sum_add_distrib,← mul_sum] at hv
  have hl : (∑ b, pay (C q ∧ Stability.common G b q) (T*α)) = T*α*pay (C q) (r G q) := by
    by_cases hc : C q
    · simp only [hc,true_and,pay_true,num_sum,r,mul_comm]
    · simp [hc]
  rw [hl,← pay_sum] at hv
  simpa only [volume,score,Fintype.sum_prod_type] using hv

end
end KWZ.Codegree
