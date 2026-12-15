import KWZ.Reservoir

/-! # Variable coefficients replace the dyadic partition in Lemma 3.6 -/
namespace KWZ.Codegree
open SimpleGraph Finset Transition
open scoped Classical
noncomputable section
variable {X : Type*} [Fintype X] {G : SimpleGraph X} {μ : X × X → ℝ}
  {C : X × X → Prop} {α R T : ℝ}

def score (G : SimpleGraph X) (μ : X × X → ℝ) (q : X × X) (b x : X) :=
  pay (joined G (b,x) q) (μ (b,x))

def volume (G : SimpleGraph X) (μ : X × X → ℝ) (q : X × X) (b : X) :=
  ∑ x, score G μ q b x

def rich (G : SimpleGraph X) (μ : X × X → ℝ) (C : X × X → Prop)
    (T α : ℝ) (q : X × X) (b : X) := C q ∧ T*α ≤ volume G μ q b

def factor (G : SimpleGraph X) (μ : X × X → ℝ) (C : X × X → Prop)
    (R T α : ℝ) (q : X × X) (b : X) :=
  pay (rich G μ C T α q b) (R * r G q * volume G μ q b)⁻¹

def weighted (G : SimpleGraph X) (μ : X × X → ℝ) (C : X × X → Prop)
    (R T α : ℝ) : Weight X :=
  fun b x u e => factor G μ C R T α e.1 b * score G μ e.1 b x *
    pay (permissible (fun z => Stability.common G z e.1) b x u e.2) (score G μ e.1 b u)

structure Coefficients (G : SimpleGraph X) (μ : X × X → ℝ) (R T α : ℝ) : Prop where
  pos : 0 < R
  scale : 8 ≤ T
  upper : 0 < α
  nn : ∀ p, 0 ≤ μ p
  bound : ∀ p, μ p ≤ α
  linear : ∀ p, μ p * r G p ≤ 1
  square : ∀ p, μ p * (r G p)^2 ≤ R

omit [Fintype X] in
lemma row_valid {q : X × X} {b x u z : X}
    (hx : joined G (b,x) q) (hu : joined G (b,u) q)
    (hp : permissible (fun z => Stability.common G z q) b x u z) : valid G b x u (q,z) := by
  obtain ⟨hbx,hq,hb,hx⟩ := hx
  obtain ⟨hbu,_,_,hu⟩ := hu
  obtain ⟨hz,hxu,hbz,hxz,huz⟩ := hp
  constructor
  · have h₁ := hb.1.ne
    have h₂ := hb.2.ne
    have h₃ := hx.1.ne
    have h₄ := hx.2.ne
    have h₅ := hu.1.ne
    have h₆ := hu.2.ne
    have h₇ := hz.1.ne.symm
    have h₈ := hz.2.ne.symm
    unfold Live at hbx hbu hq
    simp only [headList,List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil,not_or]
    tauto
  · intro c
    cases c
    · exact ⟨hx.1,hu.1,hb.1,hz.1⟩
    · exact ⟨hx.2,hu.2,hb.2,hz.2⟩

omit [Fintype X] in
lemma score_support {q : X × X} {b x : X} (hx : score G μ q b x ≠ 0) :
    joined G (b,x) q := by
  by_contra hn
  exact hx (pay_no hn _)

lemma weighted_rev (G : SimpleGraph X) (μ : X × X → ℝ) (C : X × X → Prop)
    (R T α : ℝ) (b x u : X) (e : Extra X) :
    weighted G μ C R T α b x u e = weighted G μ C R T α b u x e := by
  have he (f : X → Prop) : permissible f b x u e.2 = permissible f b u x e.2 := by
    simp only [permissible]
    grind
  unfold weighted
  rw [he,← mul_pay,← mul_pay]
  ring_nf

variable (h : Coefficients G μ R T α)

include h

lemma Coefficients.score_nn (q : X × X) (b x : X) : 0 ≤ score G μ q b x :=
  pay_nonneg _ (h.nn _)

lemma Coefficients.score_cap (q : X × X) (b x : X) : score G μ q b x ≤ α :=
  (pay_le _ (h.nn _)).trans (h.bound _)

lemma Coefficients.volume_nn (q : X × X) (b : X) : 0 ≤ volume G μ q b :=
  sum_nonneg fun _ _ => h.score_nn _ _ _

lemma Coefficients.volume_cap (q : X × X) (b : X) : volume G μ q b ≤ r G q * α := by
  unfold r
  rw [← num_sum]
  apply sum_le_sum
  intro x _
  by_cases hx : Stability.common G x q
  · rw [pay_yes hx]
    exact h.score_cap _ _ _
  · have he : ¬joined G (b,x) q := fun hx' => hx hx'.2.2.2
    rw [score,pay_no he,pay_no hx]

lemma Coefficients.factor_nn (C : X × X → Prop) (q : X × X) (b : X) :
    0 ≤ factor G μ C R T α q b :=
  pay_nonneg _ (inv_nonneg.mpr (mul_nonneg (mul_nonneg h.pos.le (r_nn G q)) (h.volume_nn _ _)))

lemma Coefficients.sound (C : X × X → Prop) : Sound G (weighted G μ C R T α) := by
  refine ⟨?_,weighted_rev _ _ _ _ _ _,?_⟩
  · intro b x u e
    exact mul_nonneg (mul_nonneg (h.factor_nn _ _ _) (h.score_nn _ _ _))
      (pay_nonneg _ (h.score_nn _ _ _))
  · rintro b x u ⟨q,z⟩ he
    unfold weighted at he
    obtain ⟨h₁,h₂⟩ := mul_ne_zero_iff.mp he
    obtain ⟨_,hx⟩ := mul_ne_zero_iff.mp h₁
    apply row_valid (score_support hx)
    · apply score_support (μ := μ)
      intro hu
      exact h₂ (by dsimp; rw [hu,pay_zero])
    · by_contra hp
      exact h₂ (pay_no hp _)

lemma Coefficients.abundant {q : X × X} {b : X} (hr : rich G μ C T α q b) :
    Abundant (score G μ q b) (fun z => Stability.common G z q) T α :=
  ⟨h.score_nn _ _,h.score_cap _ _,hr.2,
    le_of_mul_le_mul_right (hr.2.trans (h.volume_cap _ _)) h.upper,h.scale⟩

lemma Coefficients.factor_eq {q : X × X} {b : X} (hr : rich G μ C T α q b) (x : X) :
    R * (factor G μ C R T α q b * score G μ q b x * (r G q * volume G μ q b)) =
      score G μ q b x := by
  have ht : 0 < T := by linarith only [h.scale]
  have hr' : 0 < r G q := ht.trans_le (h.abundant hr).size
  have hv : 0 < volume G μ q b := (mul_pos ht h.upper).trans_le hr.2
  have hs := h.pos
  rw [factor,pay_yes hr]
  field_simp

end
end KWZ.Codegree
