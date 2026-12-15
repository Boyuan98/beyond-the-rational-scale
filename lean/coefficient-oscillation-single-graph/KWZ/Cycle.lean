import KWZ.Word

/-! # Collision-free closed walks from marked matrices -/
namespace KWZ.Walk
open Matrix Finset
open scoped Classical

variable {V E L : Type*} [Fintype V] [DecidableEq V] [Fintype E] [Fintype L]
  {M : Matrix V V ℝ} {h : V → ℝ} {s δ : ℝ} {B P : L → Matrix V V ℝ}
  {m r : ℕ}

def Separated (tag : E → L → Prop) (f : Fin m → E) : Prop :=
  ∀ i j a, tag (f i) a → tag (f j) a → i = j

noncomputable def gate (tag : E → L → Prop) (A : E → Matrix V V ℝ) (i j : Fin m) (a : L)
    (t : Fin m) (e : E) : Matrix V V ℝ :=
  if t.val = i.val ∨ t.val = j.val then (if tag e a then A e else 0) else A e

noncomputable def loss (tag : E → L → Prop) (A : E → Matrix V V ℝ) (i j : Fin m)
    (a : L) (f : Fin m → E) : ℝ :=
  if i < j then trace (word (fun t => gate tag A i j a t (f t))) else 0

omit [Fintype E] [Fintype L] in
lemma loss_nn (tag : E → L → Prop) {A : E → Matrix V V ℝ} (ha : ∀ e i j, 0 ≤ A e i j)
    (i j : Fin m) (a : L) (f : Fin m → E) : 0 ≤ loss tag A i j a f := by
  unfold loss
  split
  · apply sum_nonneg
    intro x _
    apply word_nn
    intro t x y
    unfold gate
    split
    · split
      · apply ha
      · simp
    · apply ha
  · exact le_rfl

omit [Fintype E] in
lemma charge {tag : E → L → Prop} {A : E → Matrix V V ℝ} (ha : ∀ e i j, 0 ≤ A e i j)
    {f : Fin m → E} (hn : ¬ Separated tag f) :
    trace (word fun i => A (f i)) ≤ ∑ i, ∑ j, ∑ a, loss tag A i j a f := by
  have ht : ∃ i j a, i < j ∧ tag (f i) a ∧ tag (f j) a := by
    unfold Separated at hn
    push_neg at hn
    obtain ⟨i,j,a,hi,hj,he⟩ := hn
    rcases lt_or_gt_of_ne he with h'|h'
    · exact ⟨i,j,a,h',hi,hj⟩
    · exact ⟨j,i,a,h',hj,hi⟩
  obtain ⟨i,j,a,hij,hi,hj⟩ := ht
  have he : (fun t => gate tag A i j a t (f t)) = fun t => A (f t) := by
    funext t
    by_cases ht : t.val = i.val ∨ t.val = j.val
    · rcases ht with ht|ht
      · simp [gate,Fin.ext ht,hi]
      · simp [gate,Fin.ext ht,hj]
    · simp only [gate,if_neg ht]
  have h₀ := loss_nn (m := m) tag ha
  calc
    _ = loss tag A i j a f := by rw [loss,if_pos hij,he]
    _ ≤ ∑ b, loss tag A i j b f :=
      single_le_sum (fun b _ => h₀ i j b f) (mem_univ _)
    _ ≤ ∑ k, ∑ b, loss tag A i k b f :=
      single_le_sum (f := fun k => ∑ b, loss tag A i k b f)
        (fun k _ => sum_nonneg (fun b _ => h₀ i k b f)) (mem_univ _)
    _ ≤ _ := single_le_sum (f := fun l => ∑ k, ∑ b, loss tag A l k b f)
      (fun l _ => sum_nonneg (fun k _ => sum_nonneg (fun b _ => h₀ l k b f))) (mem_univ _)

omit [Fintype L] in
lemma loss_sum {tag : E → L → Prop} {A : E → Matrix V V ℝ}
    (hm : ∑ e, A e = M) (hb : ∀ a, (∑ e, if tag e a then A e else 0) = combined M P B a)
    {i j : Fin m} (hij : i < j) (a : L) :
    ∑ f, loss tag A i j a f =
      trace (combined M P B a * M^(j.val-i.val-1) * combined M P B a * M^(m-j.val-1+i.val)) := by
  simp only [loss, if_pos hij, ← trace_sum]
  rw [word_sum (gate tag A i j a)]
  have hh : (fun t => ∑ e, gate tag A i j a t e) =
      fun t : Fin m => if t.val = i.val ∨ t.val = j.val then combined M P B a else M := by
    funext t
    by_cases hx : t.val = i.val ∨ t.val = j.val
    · simp only [gate,if_pos hx,hb]
    · simp only [gate,if_neg hx,hm]
  rw [hh,word_two M _ (Fin.lt_iff_val_lt_val.mp hij) j.isLt,
    Matrix.mul_assoc (M^i.val),Matrix.mul_assoc (M^i.val),Matrix.mul_assoc (M^i.val),
    trace_mul_comm (M^i.val),pow_add M (m-j.val-1)]
  simp only [Matrix.mul_assoc]

theorem losses (hg : LocalMarks M P B h s δ) {tag : E → L → Prop} {A : E → Matrix V V ℝ}
    (hm : ∑ e, A e = M) (hb : ∀ a, (∑ e, if tag e a then A e else 0) = combined M P B a)
    (he : m = 2*r+2) (i j : Fin m) :
    (∑ f, ∑ a, loss tag A i j a f) ≤ 4 * s * δ * trace (M^(2*r)) := by
  by_cases hij : i < j
  · rw [sum_comm]
    simp_rw [loss_sum hm hb hij]
    exact collision_bound hg (by omega)
  · simp only [loss,if_neg hij,sum_const_zero]
    linarith only [hg.sign r]

theorem charge_total (hg : LocalMarks M P B h s δ) {tag : E → L → Prop} {A : E → Matrix V V ℝ}
    (ha : ∀ e x y, 0 ≤ A e x y)
    (hm : ∑ e, A e = M) (hb : ∀ a, (∑ e, if tag e a then A e else 0) = combined M P B a)
    (he : m = 2*r+2)
    (hn : ∀ f : Fin m → E, trace (word fun t => A (f t)) ≠ 0 → ¬ Separated tag f) :
    trace (M^m) ≤ m^2 * (4 * s * δ * trace (M^(2*r))) := by
  have hu (f : Fin m → E) : trace (word fun t => A (f t)) ≤ ∑ i, ∑ j, ∑ a, loss tag A i j a f := by
    by_cases hx : trace (word fun t => A (f t)) = 0
    · rw [hx]
      exact sum_nonneg fun i _ => sum_nonneg fun j _ => sum_nonneg fun a _ => loss_nn tag ha i j a f
    · exact charge ha (hn f hx)
  have hv := sum_le_sum (s := univ) fun f _ => hu f
  rw [← trace_sum, word_sum (fun _ : Fin m => A),sum_comm] at hv
  simp only [hm,word_const] at hv
  apply hv.trans
  calc
    _ ≤ ∑ _i : Fin m, ∑ _j : Fin m, 4 * s * δ * trace (M^(2*r)) := by
      apply sum_le_sum
      intro i _
      rw [sum_comm]
      exact sum_le_sum fun j _ => losses hg hm hb he i j
    _ = _ := by simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]; ring

theorem clean_cycle [Nonempty V] (hg : LocalMarks M P B h s δ)
    {tag : E → L → Prop} {A : E → Matrix V V ℝ} {src dst : E → V}
    (ha : ∀ e x y, 0 ≤ A e x y)
    (hs : ∀ e x y, A e x y ≠ 0 → src e = x ∧ dst e = y)
    (hm : ∑ e, A e = M) (hb : ∀ a, (∑ e, if tag e a then A e else 0) = combined M P B a)
    (he : m = 2*r+2) {b : ℝ} (hp : 0 < b) (hd : Fintype.card V ≤ b^m)
    (ht : (m:ℝ)^2 * (4*s*δ*b^2) < 1) :
    ∃ f : Fin m → E, Separated tag f ∧ (∃ v, Link src dst f v v) ∧
      ∀ i, A (f i) (src (f i)) (dst (f i)) ≠ 0 := by
  have hv : ∃ f : Fin m → E, trace (word fun t => A (f t)) ≠ 0 ∧ Separated tag f := by
    by_contra! hx
    have hc := charge_total hg ha hm hb he hx
    have he' : 2*(r+1) = m := by omega
    have hr := moment_ratio hg.normal.symm hg.normal.fixed hg.normal.pos hp r
      (by rw [he']; exact hd)
    have ht' := unit_moment hg.normal.symm hg.normal.fixed hg.normal.pos (r+1)
    rw [he'] at hr ht'
    have hu : 0 ≤ (m:ℝ)^2 * (4*s*δ) :=
      mul_nonneg (sq_nonneg _) (mul_nonneg (mul_nonneg (by norm_num) hg.nonneg) hg.prob)
    have hw := mul_le_mul_of_nonneg_left hr hu
    have hz := mul_lt_mul_of_pos_right ht (lt_of_lt_of_le (by norm_num) ht')
    linarith only [hc,hw,hz]
  obtain ⟨f,hf,hsep⟩ := hv
  obtain ⟨v,_,hv⟩ := exists_ne_zero_of_sum_ne_zero hf
  obtain ⟨hp',ha'⟩ := link_of_ne hs (f := f) (x := v) (y := v) hv
  exact ⟨f,hsep,⟨v,hp'⟩,ha'⟩

end KWZ.Walk
