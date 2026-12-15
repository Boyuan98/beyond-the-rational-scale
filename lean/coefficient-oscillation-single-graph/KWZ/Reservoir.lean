import KWZ.Buckets

/-! # A weighted choice of the next point with an independent reserve -/
namespace KWZ.Codegree
open SimpleGraph Finset Transition
open scoped Classical
noncomputable section
variable {X : Type*} [Fintype X] {ν : X → ℝ} {T α : ℝ}

def choices (ν : X → ℝ) (p : X → X → Prop) := ∑ u, ∑ z, pay (p u z) (ν u)

def permissible (f : X → Prop) (b x u z : X) := f z ∧ x ≠ u ∧ b ≠ z ∧ x ≠ z ∧ u ≠ z

lemma choices_nn (hn : ∀ u, 0 ≤ ν u) (p : X → X → Prop) : 0 ≤ choices ν p :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => pay_nonneg _ (hn _)

lemma choices_le (hn : ∀ u, 0 ≤ ν u) {p q : X → X → Prop} (hp : ∀ u z, p u z → q u z) :
    choices ν p ≤ choices ν q := sum_le_sum fun u _ =>
  sum_le_sum fun z _ => pay_mono (hp u z) (hn _)

lemma choices_or (hn : ∀ u, 0 ≤ ν u) (p q : X → X → Prop) :
    choices ν (fun u z => p u z ∨ q u z) ≤ choices ν p + choices ν q := by
  simp only [choices,← sum_add_distrib]
  exact sum_le_sum fun _ _ => sum_le_sum fun _ _ => pay_union _ _ (hn _)

lemma choices_union (hn : ∀ u, 0 ≤ ν u) {p q t : X → X → Prop}
    (h : ∀ u z, p u z → q u z ∨ t u z) :
    choices ν p ≤ choices ν q + choices ν t :=
  (choices_le hn h).trans (choices_or hn q t)

lemma choices_next (ν : X → ℝ) (a : X) (f : X → Prop) :
    choices ν (fun u z => a = u ∧ f z) = num f * ν a := by
  simp only [choices,pay_and,← pay_sum,pay_choose,num_sum]

lemma choices_extra (ν : X → ℝ) (v : X → X) :
    choices ν (fun u z => v u = z) = ∑ u, ν u := by
  simp only [choices,pay_choose]

lemma choices_all (ν : X → ℝ) (f : X → Prop) :
    choices ν (fun _ z => f z) = num f * ∑ u, ν u := by
  simp only [choices,num_sum,mul_sum]

lemma choices_upper (hn : ∀ u, 0 ≤ ν u) (f : X → Prop) (b x : X) :
    choices ν (permissible f b x) ≤ num f * ∑ u, ν u := by
  rw [← choices_all]
  exact choices_le hn (fun _ _ h => h.1)

lemma choices_loss (hn : ∀ u, 0 ≤ ν u) (f : X → Prop) (b x : X) :
    num f * (∑ u, ν u) ≤ choices ν (permissible f b x) + num f * ν x + 3 * ∑ u, ν u := by
  let p := permissible f b x
  let q := fun u z => x = u ∧ f z
  let c := fun _u : X => fun z => b = z
  let d := fun _u : X => fun z => x = z
  let e := fun u z : X => u = z
  let r := fun u z => c u z ∨ d u z ∨ e u z
  have h₁ := choices_union (p := fun _ z => f z) (q := p)
    (t := fun u z => q u z ∨ r u z) hn (by unfold p permissible q r c d e; tauto)
  have h₂ := choices_or hn q r
  have h₃ := choices_or hn c (fun u z => d u z ∨ e u z)
  have h₄ := choices_or hn d e
  have hq : choices ν q = num f * ν x := choices_next ν _ _
  have hc : choices ν c = ∑ u, ν u := choices_extra ν (fun _ => b)
  have hd : choices ν d = ∑ u, ν u := choices_extra ν (fun _ => x)
  have he : choices ν e = ∑ u, ν u := choices_extra ν id
  rw [choices_all] at h₁
  change num f * (∑ u, ν u) ≤ choices ν p + _ + _
  change choices ν r ≤ _ at h₃
  linarith only [h₁,h₂,h₃,h₄,hq,hc,hd,he]

lemma choices_hits (hn : ∀ u, 0 ≤ ν u) (f : X → Prop) (b x a : X) :
    choices ν (fun u z => permissible f b x u z ∧ (a = u ∨ a = z)) ≤
      num f * ν a + ∑ u, ν u := by
  rw [← choices_next,← choices_extra ν (fun _ => a)]
  apply choices_union hn
  unfold permissible
  tauto

structure Abundant (ν : X → ℝ) (f : X → Prop) (T α : ℝ) : Prop where
  nn : ∀ u, 0 ≤ ν u
  cap : ∀ u, ν u ≤ α
  mass : T*α ≤ ∑ u, ν u
  size : T ≤ num f
  scale : 8 ≤ T

variable {f : X → Prop}

lemma Abundant.next (h : Abundant ν f T α) (a : X) :
    T * (num f * ν a) ≤ num f * ∑ u, ν u := by
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left
    ((mul_le_mul_of_nonneg_left (h.cap a) (by linarith only [h.scale] : 0 ≤ T)).trans h.mass)
      (num_nn f)

lemma Abundant.extra (h : Abundant ν f T α) : T * (∑ u, ν u) ≤ num f * ∑ u, ν u :=
  mul_le_mul_of_nonneg_right h.size (sum_nonneg fun _ _ => h.nn _)

lemma Abundant.many (h : Abundant ν f T α) (b x : X) :
    num f * (∑ u, ν u) ≤ 2 * choices ν (permissible f b x) := by
  have hn := mul_nonneg (num_nn f) (h.nn x)
  have hu := sum_nonneg (s := univ) fun u _ => h.nn u
  linarith only [choices_loss h.nn f b x,h.next x,h.extra,
    mul_le_mul_of_nonneg_right h.scale hn,mul_le_mul_of_nonneg_right h.scale hu]

lemma Abundant.hit (h : Abundant ν f T α) (b x a : X) :
    T * choices ν (fun u z => permissible f b x u z ∧ (a = u ∨ a = z)) ≤
      4 * choices ν (permissible f b x) := by
  have ht : 0 ≤ T := by linarith only [h.scale]
  linarith only [mul_le_mul_of_nonneg_left (choices_hits h.nn f b x a) ht,h.next a,h.extra,h.many b x]

end
end KWZ.Codegree
