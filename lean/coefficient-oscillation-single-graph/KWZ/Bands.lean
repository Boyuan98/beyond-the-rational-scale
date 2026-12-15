import KWZ.WeightedCount

/-! # The medium range and mixed incidences without dyadic summation -/
namespace KWZ.Codegree
open SimpleGraph Finset Transition
open scoped Classical
noncomputable section

variable {X : Type*} [Fintype X] {G : SimpleGraph X} {μ : X × X → ℝ}
  {D T A α R U Z b : ℝ}

structure Budget (G : SimpleGraph X) (D b T R U Z : ℝ) : Prop where
  free : Fixed.H.Free G
  cap : Cap G D
  scale : 8 ≤ T
  size : 57600*U < Fintype.card X
  dim : (Fintype.card X:ℝ)^2 ≤ b^58
  tiny : 1000000000*b^2 < T
  pos : 0 < b
  lower : 1 ≤ U
  factor : D ≤ R*U
  enough : (Fintype.card X:ℝ)^3 * U * T ≤ Z^2
  positive : 0 ≤ Z

lemma Budget.total_bound {w : Weight X} (h : Budget G D b T R U Z)
    (hw : Shares G w μ R)
    (he : (∀ a b x, T * part w b x (port a) ≤ 8 * mass w b x) ∨
      (∀ a x, ∑ b, part w b x (port a) ≤ 8 * U)) :
    total w ≤ Z := by
  have hs := hw.limits h.cap h.factor h.lower (by linarith only [h.scale] : 0 < T) he
  exact (sq_le_sq₀ hw.total_nonneg h.positive).mp
    ((transition_bound h.free hs h.pos h.dim h.tiny (by linarith only [h.scale]) h.size).le.trans
      h.enough)

theorem Budget.incident_bound (h : Budget G D b T R U Z)
    (hc : Coefficients G μ R T α) (C : X × X → Prop) :
    incidence G μ C ≤ T*α * (∑ q, pay (C q) (r G q)) + 2*R*Z := by
  apply (hc.incidence C).trans
  have hz := h.total_bound (hc.shares C) (Or.inl (hc.spread C))
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hz (mul_nonneg (by norm_num) hc.pos.le))

def huge (G : SimpleGraph X) (A : ℝ) (p : X × X) := Live p ∧ A^2 < r G p
def medium (G : SimpleGraph X) (A : ℝ) (p : X × X) := Live p ∧ A < r G p ∧ r G p ≤ A^2
def large (G : SimpleGraph X) (A : ℝ) (p : X × X) := Live p ∧ A < r G p
def small (G : SimpleGraph X) (A : ℝ) (p : X × X) := Live p ∧ 4 ≤ r G p ∧ r G p ≤ A
def tail (G : SimpleGraph X) (A : ℝ) := ∑ q, pay (large G A q) (r G q)
def mixed (G : SimpleGraph X) (A : ℝ) :=
  ∑ q, pay (large G A q) (num fun p => joined G p q ∧ r G p ≤ A)
def low (G : SimpleGraph X) (A : ℝ) (p : X × X) := pay (r G p ≤ A) A⁻¹
def mid (G : SimpleGraph X) (A : ℝ) (p : X × X) := pay (medium G A p) (r G p)⁻¹

lemma mid_coeff (G : SimpleGraph X) (ha : 2 ≤ A) (ht : 8 ≤ T) :
    Coefficients G (mid G A) (A^2) T A⁻¹ := by
  have hp : 0 < A := by linarith
  refine ⟨by positivity,ht,by positivity,fun _ => pay_nonneg _ (inv_nonneg.mpr (r_nn G _)),
    ?_,?_,?_⟩
  · intro p
    refine pay_test (by positivity) fun h => ?_
    simpa only [one_div] using one_div_le_one_div_of_le hp h.2.1.le
  · intro p
    unfold mid
    rw [← pay_mul]
    exact pay_test zero_le_one (fun h => le_of_eq
      (inv_mul_cancel₀ (hp.trans h.2.1).ne'))
  · intro p
    unfold mid
    rw [← pay_mul]
    refine pay_test (sq_nonneg _) fun h => ?_
    rw [sq,← mul_assoc,inv_mul_cancel₀ (hp.trans h.2.1).ne',one_mul]
    exact h.2.2

lemma low_coeff (G : SimpleGraph X) (ha : 2 ≤ A) (ht : 8 ≤ T) :
    Coefficients G (low G A) A T A⁻¹ := by
  have hp : 0 < A := by linarith
  have hl : 0 ≤ A⁻¹ := by positivity
  refine ⟨hp,ht,by positivity,fun _ => pay_nonneg _ hl,fun _ => pay_le _ hl,?_,?_⟩
  · intro p
    unfold low
    rw [← pay_mul]
    refine pay_test zero_le_one fun h => ?_
    exact (mul_le_mul_of_nonneg_left h hl).trans_eq (inv_mul_cancel₀ hp.ne')
  · intro p
    unfold low
    rw [← pay_mul]
    refine pay_test hp.le fun h => ?_
    rw [sq,← mul_assoc]
    exact (mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left h hl).trans_eq
      (inv_mul_cancel₀ hp.ne')) (r_nn G p)).trans (by rwa [one_mul])

lemma medium_charge (G : SimpleGraph X) (ha : 2 ≤ A) :
    ∑ p, pay (medium G A p) (r G p) ≤ 2*incidence G (mid G A) (fun _ => True) := by
  simp only [incidence,pay_true]
  rw [sum_comm (f := fun q p => pay (joined G p q) (mid G A p)),mul_sum]
  apply sum_le_sum
  intro p _
  rw [num_sum]
  by_cases hh : medium G A p
  · rw [mid,pay_yes hh,pay_yes hh,← mul_assoc,← div_eq_mul_inv,
      le_div_iff₀ (by linarith only [ha,hh.2.1] : 0 < r G p)]
    have hr : 2 ≤ r G p := ha.trans hh.2.1.le
    nlinarith only [joined_num G hh.1,mul_le_mul_of_nonneg_right hr (r_nn G p)]
  · simp [mid,hh]

lemma Budget.medium_bound (h : Budget G D b T (A^2) U Z) (ha : 2 ≤ A) :
    ∑ p, pay (medium G A p) (r G p) ≤
      2 * (T*A⁻¹ * ((Fintype.card X:ℝ)*D^2) + 2*A^2*Z) := by
  have hx := h.incident_bound (mid_coeff G ha h.scale) (fun _ => True)
  simp only [pay_true] at hx
  apply (medium_charge G ha).trans
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply hx.trans
  exact add_le_add (mul_le_mul_of_nonneg_left (path_cap G h.cap)
    (mul_nonneg (by linarith only [h.scale]) (inv_nonneg.mpr (by linarith)))) le_rfl

lemma mixed_eq (G : SimpleGraph X) (ha : 2 ≤ A) :
    mixed G A = A * incidence G (low G A) (large G A) := by
  have hp : 0 < A := by linarith
  unfold incidence mixed
  rw [mul_sum]
  apply sum_congr rfl
  intro q _
  rw [← mul_pay]
  congr 1
  unfold num
  rw [mul_sum]
  apply sum_congr rfl
  intro p _
  by_cases hh : joined G p q <;> by_cases hp' : r G p ≤ A <;>
    simp [low,hh,hp',hp.ne']

lemma Budget.mixed_bound (h : Budget G D b T A U Z) (ha : 2 ≤ A) :
    mixed G A ≤ T * tail G A + 2*A^2*Z := by
  have hp : 0 < A := by linarith
  rw [mixed_eq G ha]
  apply (mul_le_mul_of_nonneg_left (h.incident_bound (low_coeff G ha h.scale)
    (large G A)) hp.le).trans
  unfold tail
  rw [mul_add,← mul_assoc A (T*A⁻¹),mul_left_comm A T,mul_inv_cancel₀ hp.ne',mul_one]
  exact le_of_eq (by ring)

end
end KWZ.Codegree
