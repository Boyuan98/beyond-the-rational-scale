import KWZ.PairCount

/-! # Local label bounds for the paired network -/
namespace KWZ.Transition
open SimpleGraph Finset KWZ.Walk
open scoped Classical
noncomputable section
variable {X : Type*} [Fintype X] {G : SimpleGraph X} {w : Weight X} {T U : ℝ}

def stat (w : Weight X) (x y : X) (P : X → X → Extra X → Prop) :=
  ∑ b, part w b x (P b) * mass w b y

def marks (a b u : X) (p : Extra X) := a = b ∨ wit a u p ∨ port a u p

lemma Sound.stat_union (h : Sound G w) (x y : X) (P Q : X → X → Extra X → Prop) :
    stat w x y (fun b u p => P b u p ∨ Q b u p) ≤ stat w x y P + stat w x y Q := by
  unfold stat
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro b _
  rw [← add_mul]
  exact mul_le_mul_of_nonneg_right (h.part_union _ _ _ _) (h.mass_nonneg _ _)

lemma Limits.stat_small (h : Limits G w T U) (x y : X) (P : X → Extra X → Prop)
    (hp : (∑ b, part w b x P) ≤ 8*U) : stat w x y (fun _ => P) ≤ 64*U := by
  calc
    _ ≤ ∑ b, part w b x P * 8 := sum_le_sum fun b _ =>
      mul_le_mul_of_nonneg_left (h.cap _ _) (h.part_nonneg _ _ _)
    _ ≤ _ := by rw [← sum_mul]; linarith only [hp]

lemma Sound.raw_nn (h : Sound G w) (a : X × X) : 0 ≤ raw w a :=
  sum_nonneg fun _ _ => mul_nonneg (h.mass_nonneg _ _) (h.mass_nonneg _ _)

lemma Limits.stat_port (h : Limits G w T U) (x y a : X) :
    T * stat w x y (fun _ => port a) ≤ 8 * raw w (x,y) + 64 * (U*T) := by
  rcases h.ends with he|he
  · apply le_add_of_le_of_nonneg _ (mul_nonneg (by norm_num)
      (mul_nonneg (by linarith only [h.hu]) h.ht.le))
    simp only [stat,raw,mul_sum,← mul_assoc]
    exact sum_le_sum fun b _ => mul_le_mul_of_nonneg_right (he a b x) (h.mass_nonneg b y)
  · have hb := mul_le_mul_of_nonneg_left (h.stat_small x y _ (he a x)) h.ht.le
    linarith only [hb,h.raw_nn (x,y)]

lemma Limits.stat_label (h : Limits G w T U) (x y a : X) :
    T * stat w x y (marks a) ≤ 8 * raw w (x,y) + 192 * (U*T) := by
  have h₁ := h.stat_union x y (fun b _ _ => a = b) (fun _ u p => wit a u p ∨ port a u p)
  have h₂ := h.stat_union x y (fun _ => wit a) (fun _ => port a)
  have hp : stat w x y (fun b _ _ => a = b) ≤ 64 := by
    simp only [stat,part_fixed,← pay_mul,pay_choose]
    exact (mul_le_mul (h.cap _ _) (h.cap _ _) (h.mass_nonneg _ _) (by norm_num)).trans
      (by norm_num)
  have hw := h.stat_small x y (wit a) (h.fixedX a x)
  have hs : stat w x y (marks a) ≤ stat w x y (fun _ => port a) + 128 * U := by
    unfold marks
    linarith only [h₁,h₂,hp,hw,h.hu]
  linarith only [mul_le_mul_of_nonneg_left hs h.ht.le,h.stat_port x y a]

lemma raw_swap (w : Weight X) (x y : X) : raw w (y,x) = raw w (x,y) := by
  unfold raw
  exact sum_congr rfl fun _ _ => mul_comm _ _

omit [Fintype X] in
lemma Sound.step_pay (h : Sound G w) (x y b u t a : X) (p q : Extra X)
    (P : Prop) (hp : P → marks a b u p ∨ marks a b t q) :
    pay P (paired w (x,y) (u,t) (b,p,q)) ≤
      pay (marks a b u p) (w b x u p) * w b y t q +
      w b x u p * pay (marks a b t q) (w b y t q) := by
  rw [← pay_mul,← mul_pay]
  have hz := mul_nonneg (h.nn b x u p) (h.nn b y t q)
  apply le_trans _ (pay_union _ _ hz)
  unfold paired
  split
  · exact pay_mono hp hz
  · rw [pay_zero]; apply pay_nonneg _ hz

lemma Sound.bound_local (h : Sound G w) (x y a : X) (P : X × X → X × X → Payload X → Prop)
    (hp : ∀ b u t p q, P (x,y) (u,t) (b,p,q) → marks a b u p ∨ marks a b t q) :
    avoid (paired w) P (x,y) ≤ stat w x y (marks a) + stat w y x (marks a) := by
  unfold avoid
  rw [local_sum]
  unfold stat
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro b _
  rw [mul_comm (part _ _ y _)]
  calc
    _ ≤ ∑ u, ∑ p, ∑ t, ∑ q,
        (pay (marks a b u p) (w b x u p) * w b y t q +
        w b x u p * pay (marks a b t q) (w b y t q)) :=
      sum_le_sum fun u _ => sum_le_sum fun p _ => sum_le_sum fun t _ => sum_le_sum fun q _ =>
        h.step_pay x y b u t a p q _ (hp b u t p q)
    _ = _ := by simp only [sum_add_distrib,← mul_sum,← sum_mul,part,mass]

def threshold (w : Weight X) (T U : ℝ) (p : X × X) := (raw w p + U*T)/8

lemma Limits.local_bound (h : Limits G w T U) (a : X) (z : X × X)
    (P : X × X → X × X → Payload X → Prop)
    (hp : ∀ b u t p q, P z (u,t) (b,p,q) → marks a b u p ∨ marks a b t q) :
    avoid (paired w) P z ≤ (4096/T) * threshold w T U z := by
  obtain ⟨x,y⟩ := z
  have hu := mul_le_mul_of_nonneg_left (h.bound_local x y a P hp) h.ht.le
  have hv := h.stat_label y x a
  rw [raw_swap] at hv
  unfold threshold
  rw [div_mul_eq_mul_div,le_div_iff₀ h.ht]
  linarith only [hu,hv,h.stat_label x y a,h.raw_nn (x,y),
    mul_nonneg (show 0 ≤ U by linarith only [h.hu]) h.ht.le]

lemma Limits.vertices (h : Limits G w T U) (a : X) (z : X × X) :
    spread (paired w) (fun y => a ∈ resident y) z ≤ (4096/T) * threshold w T U z := by
  apply h.local_bound a
  intro b u t p q
  simp only [resident,mem_insert,mem_singleton,marks,port]
  tauto

lemma Limits.edges (h : Limits G w T U) (a : X) (z : X × X) :
    visible (paired w) (fun e => a ∈ colors e) z ≤ (4096/T) * threshold w T U z := by
  apply h.local_bound a
  intro b u t p q
  simp only [colors,mem_insert,mem_singleton,marks,port,wit]
  tauto

end
end KWZ.Transition
