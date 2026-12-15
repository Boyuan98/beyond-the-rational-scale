import KWZ.Pairs

/-! # Marginals given a pair of witnesses -/
namespace KWZ.Codegree
open SimpleGraph Finset Transition
open scoped Classical
noncomputable section

variable {X : Type*} [Fintype X] {G : SimpleGraph X} {w : Weight X}
  {μ : X × X → ℝ} {D R T U : ℝ}

def incident (a : X) (q : X × X) := a = q.1 ∨ a = q.2

omit [Fintype X] in
lemma adjacent_at {a x : X} {p q : X × X} (hq : joined G p q)
    (ha : incident a q) (hx : incident x p) : G.Adj a x := by
  obtain ⟨_,_,h₁,h₂⟩ := hq
  rcases ha with ha|ha <;> rcases hx with hx|hx <;> subst a x
  · exact h₁.1.symm
  · exact h₂.1.symm
  · exact h₁.2.symm
  · exact h₂.2.symm

lemma joined_at (G : SimpleGraph X) (p : X × X) (a : X) :
    num (fun q => joined G p q ∧ incident a q) ≤ 2*r G p := by
  let c := fun x => Stability.common G x p
  have ha : num (fun x => a = x) = 1 := pay_choose a (fun _ => 1)
  have h₁ := num_prod (fun x => a = x) c
  have h₂ := num_prod c (fun x => a = x)
  apply le_trans _ ((num_or (fun q : X × X => a = q.1 ∧ c q.2)
    (fun q : X × X => c q.1 ∧ a = q.2)).trans _)
  · apply num_mono
    rintro q ⟨hq,hi⟩
    obtain ⟨_,_,hu,hv⟩ := (join_flip G p q).mp hq
    rcases hi with hi|hi
    · exact Or.inl ⟨hi,hv⟩
    · exact Or.inr ⟨hu,hi⟩
  · rw [h₁,h₂,ha,one_mul,mul_one,two_mul]
    exact le_rfl

def bucket (w : Weight X) (p q : X × X) := ∑ u, ∑ z, w p.1 p.2 u (q,z)

lemma bucket_nn (hs : Sound G w) (p q : X × X) : 0 ≤ bucket w p q :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => hs.nn _ _ _ _

lemma mass_eq (w : Weight X) (b x : X) : mass w b x = ∑ q, bucket w (b,x) q := by
  unfold mass bucket
  simp only [Fintype.sum_prod_type]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [sum_comm]

lemma total_eq (w : Weight X) : total w = ∑ q, ∑ p, bucket w p q := by
  rw [sum_comm]
  unfold total
  simp only [Fintype.sum_prod_type,mass_eq]

lemma wit_eq (w : Weight X) (a b x : X) :
    part w b x (wit a) = ∑ q, pay (incident a q) (bucket w (b,x) q) := by
  unfold part bucket wit incident
  simp only [Fintype.sum_prod_type,pay_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [sum_comm]

structure Shares (G : SimpleGraph X) (w : Weight X) (μ : X × X → ℝ) (R : ℝ) : Prop
    extends Sound G w where
  pos : 0 < R
  coeff : ∀ p, 0 ≤ μ p
  degree : ∀ p, μ p * r G p ≤ 1
  square : ∀ p, μ p * (r G p)^2 ≤ R
  bound : ∀ p q, R * bucket w p q ≤ pay (joined G p q) (μ p)

lemma Shares.mass_le (h : Shares G w μ R) (b x : X) : mass w b x ≤ 1 := by
  apply le_of_mul_le_mul_left _ h.pos
  rw [mass_eq,mul_one,mul_sum]
  apply le_trans (sum_le_sum fun q _ => h.bound (b,x) q)
  rw [num_sum,mul_comm]
  exact (mul_le_mul_of_nonneg_left (joined_le G _) (h.coeff _)).trans (h.square _)

lemma Shares.paid_at (h : Shares G w μ R) (a b x : X) :
    R * part w b x (wit a) ≤ 2 := by
  rw [wit_eq,mul_sum]
  calc
    _ ≤ ∑ q, pay (joined G (b,x) q ∧ incident a q) (μ (b,x)) := by
      apply sum_le_sum
      intro q _
      by_cases hi : incident a q
      · simp only [hi,pay_true,and_true]
        exact h.bound _ _
      · simp [hi]
    _ ≤ _ := by
      rw [num_sum]
      have hx := mul_le_mul_of_nonneg_right (joined_at G (b,x) a) (h.coeff (b,x))
      linarith only [hx,h.degree (b,x)]

lemma Shares.adj_charge (h : Shares G w μ R) (a y : X) (p : X × X) (hy : incident y p) :
    R * part w p.1 p.2 (wit a) ≤ pay (G.Adj a y) 2 := by
  by_cases ha : G.Adj a y
  · rw [pay_yes ha]
    exact h.paid_at _ _ _
  · rw [pay_no ha,wit_eq,mul_sum]
    apply sum_nonpos
    intro q _
    by_cases hi : incident a q
    · rw [pay_yes hi]
      have hx : ¬joined G p q := fun hq => ha (adjacent_at hq hi hy)
      exact (h.bound p q).trans (le_of_eq (pay_no hx _))
    · rw [pay_no hi,mul_zero]

lemma Shares.witness_budgets (h : Shares G w μ R) (hd : Cap G D) (hu : D ≤ R*U)
    (hu' : 1 ≤ U) (a : X) (f : X → X × X) (hf : ∀ y, incident y (f y)) :
    ∑ y, part w (f y).1 (f y).2 (wit a) ≤ 8*U := by
  apply le_of_mul_le_mul_left _ h.pos
  rw [mul_sum]
  apply (sum_le_sum fun y _ => h.adj_charge a y (f y) (hf y)).trans
  rw [num_sum]
  have ha : num (G.Adj a) ≤ R*U := (hd a).trans hu
  linarith only [ha,mul_nonneg h.pos.le (show 0 ≤ U by linarith only [hu'])]

lemma Shares.limits (h : Shares G w μ R) (hd : Cap G D) (hu : D ≤ R*U)
    (hu' : 1 ≤ U) (ht : 0 < T)
    (he : (∀ a b x, T * part w b x (port a) ≤ 8 * mass w b x) ∨
      (∀ a x, ∑ b, part w b x (port a) ≤ 8 * U)) : Limits G w T U :=
  ⟨h.toSound,ht,hu',fun b x => (h.mass_le b x).trans (by norm_num),
    fun a b => h.witness_budgets hd hu hu' a (fun x => (b,x)) (fun _ => Or.inr rfl),
    fun a x => h.witness_budgets hd hu hu' a (fun b => (b,x)) (fun _ => Or.inl rfl),he⟩

end
end KWZ.Codegree
