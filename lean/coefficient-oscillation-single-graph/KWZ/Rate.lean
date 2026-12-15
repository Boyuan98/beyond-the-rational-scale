import KWZ.Pairs

/-!
# Uniform finite counting
Everything reduces to finite real sums and equivalences of finite sets.
-/
namespace KWZ.Uniform
open Finset Codegree Transition
open scoped Classical
noncomputable section
variable {X Y K : Type*} [Fintype X] [Fintype Y] [Fintype K]

def size (X : Type*) [Fintype X] : ℝ := Fintype.card X
def avg (f : X → ℝ) := (∑ x, f x) / size X
def rate (p : X → Prop) := num p / size X

lemma size_nn (X : Type*) [Fintype X] : 0 ≤ size X := Nat.cast_nonneg _
lemma size_pos (X : Type*) [Fintype X] [Nonempty X] : 0 < size X := Nat.cast_pos.mpr Fintype.card_pos
lemma size_prod (X Y : Type*) [Fintype X] [Fintype Y] : size (X × Y) = size X * size Y := by
  simp [size,Fintype.card_prod]
lemma size_fin (n : ℕ) : size (Fin n) = n := by simp [size]
lemma size_fun (X Y : Type*) [Fintype X] [Fintype Y] [DecidableEq X] :
    size (X → Y) = size Y ^ Fintype.card X := by simp [size]

lemma avg_const [Nonempty X] (c : ℝ) : avg (fun _ : X => c) = c := by
  unfold avg
  rw [sum_const,card_univ,nsmul_eq_mul,div_eq_iff (size_pos X).ne',mul_comm]
  rfl

lemma rate_nn (p : X → Prop) : 0 ≤ rate p := div_nonneg (num_nn _) (size_nn _)

lemma rate_true [Nonempty X] : rate (fun _ : X => True) = 1 := by
  change avg (fun _ : X => pay True 1) = 1
  rw [avg_const,pay_true]

lemma rate_false : rate (fun _ : X => False) = 0 := by simp [rate,num]

lemma rate_le {p q : X → Prop} (h : ∀ x, p x → q x) : rate p ≤ rate q :=
  div_le_div_of_nonneg_right (num_mono h) (size_nn _)

lemma rate_or (p q : X → Prop) : rate (fun x => p x ∨ q x) ≤ rate p + rate q := by
  unfold rate
  rw [← add_div]
  exact div_le_div_of_nonneg_right (num_or p q) (size_nn _)

lemma rate_cover {p q s : X → Prop} (h : ∀ x, p x → q x ∨ s x) :
    rate p ≤ rate q + rate s := (rate_le h).trans (rate_or q s)

lemma rate_compl [Nonempty X] (p : X → Prop) : rate p + rate (fun x => ¬p x) = 1 := by
  unfold rate num
  rw [← add_div,← sum_add_distrib]
  simp_rw [← pay_split]
  exact avg_const _

lemma avg_equiv (e : X ≃ Y) (f : Y → ℝ) : avg (fun x => f (e x)) = avg f := by
  unfold avg size
  rw [Equiv.sum_comp,Fintype.card_congr e]

lemma rate_equiv (e : X ≃ Y) (p : Y → Prop) : rate (fun x => p (e x)) = rate p :=
  avg_equiv e (fun y => pay (p y) 1)

lemma avg_prod (f : X × Y → ℝ) :
    avg f = avg fun x => avg (fun y => f (x,y)) := by
  unfold avg
  rw [size_prod,Fintype.sum_prod_type,← Walk.sum_divide]
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

lemma rate_prod (p : X × Y → Prop) :
    rate p = avg fun x => rate (fun y => p (x,y)) :=
  avg_prod (fun z => pay (p z) 1)

lemma avg_bound [Nonempty X] {f : X → ℝ} {b : ℝ} (h : ∀ x, f x ≤ b) : avg f ≤ b := by
  have he : avg f ≤ avg (fun _ : X => b) :=
    div_le_div_of_nonneg_right (sum_le_sum fun x _ => h x) (size_nn X)
  rwa [avg_const] at he

lemma rate_snd [Nonempty X] (p : Y → Prop) :
    rate (fun t : X × Y => p t.2) = rate p := by
  rw [rate_prod]
  exact avg_const (X := X) (rate p)

lemma rate_fst [Nonempty Y] (p : X → Prop) :
    rate (fun t : X × Y => p t.1) = rate p := by
  rw [← rate_equiv (Equiv.prodComm Y X)]
  exact rate_snd p

lemma rate_cond [Nonempty X] {p : X × Y → Prop} {b : ℝ}
    (h : ∀ x, rate (fun y => p (x,y)) ≤ b) : rate p ≤ b := by
  rw [rate_prod]
  exact avg_bound h

lemma rate_any (p : K → X → Prop) :
    rate (fun x => ∃ k, p k x) ≤ ∑ k, rate (p k) := by
  unfold rate num
  rw [← Walk.sum_divide,sum_comm (f := fun k x => pay (p k x) 1)]
  apply div_le_div_of_nonneg_right _ (size_nn _)
  apply sum_le_sum
  intro x _
  apply pay_test (sum_nonneg fun _ _ => pay_nonneg _ zero_le_one)
  rintro ⟨k,hk⟩
  have he := single_le_sum (f := fun t => pay (p t x) 1)
    (fun _ _ => pay_nonneg _ zero_le_one) (mem_univ k)
  simpa only [pay_yes hk] using he

lemma rate_union {p : K → X → Prop} {b : ℝ} (h : ∀ k, rate (p k) ≤ b) :
    rate (fun x => ∃ k, p k x) ≤ size K * b := by
  apply (rate_any p).trans
  have hx := sum_le_sum (s := univ) fun k _ => h k
  rwa [sum_const,card_univ,nsmul_eq_mul] at hx

lemma rate_point (x : X) : rate (fun y => x = y) = 1 / size X := by
  unfold rate num
  rw [pay_choose]

variable [DecidableEq K]

def swapAt (i : K) : X × (K → X) ≃ X × (K → X) where
  toFun t := (t.2 i, Function.update t.2 i t.1)
  invFun t := (t.2 i, Function.update t.2 i t.1)
  left_inv t := by simp
  right_inv t := by simp

lemma fresh [Nonempty X] (i : K) (f : (K → X) → ℝ) :
    avg f = avg fun x : X => avg fun v : K → X => f (Function.update v i x) := by
  have he := avg_equiv (swapAt (X := X) i) (fun p => f p.2)
  rw [avg_prod,avg_prod] at he
  exact ((avg_const (X := X) (avg f)).symm.trans he.symm)

lemma rate_fresh [Nonempty X] (i : K) (p : (K → X) → Prop) :
    rate p = avg fun x : X => rate fun v : K → X => p (Function.update v i x) :=
  fresh i (fun v => pay (p v) 1)

lemma coord₁ [Nonempty X] (i : K) (p : X → Prop) :
    rate (fun v : K → X => p (v i)) = rate p := by
  change avg (fun v : K → X => pay (p (v i)) 1) = _
  rw [fresh i]
  simp only [Function.update_self,avg_const]
  rfl

lemma coord₂ [Nonempty X] {i j : K} (h : i ≠ j) (p : X × X → Prop) :
    rate (fun v : K → X => p (v i,v j)) = rate p := by
  rw [rate_fresh i,rate_prod]
  simp only [Function.update_self,Function.update_of_ne h.symm]
  congr 1
  funext x
  exact coord₁ j (fun y => p (x,y))

lemma coord₃ [Nonempty X] {i j k : K} (h : i ≠ j) (h' : i ≠ k) (h'' : j ≠ k)
    (p : X × X × X → Prop) :
    rate (fun v : K → X => p (v i,v j,v k)) = rate p := by
  rw [rate_fresh i,rate_prod]
  simp only [Function.update_self,Function.update_of_ne h.symm,Function.update_of_ne h'.symm]
  congr 1
  funext x
  exact coord₂ h'' (fun y => p (x,y))

lemma rate_diag [Nonempty X] : rate (fun p : X × X => p.1 = p.2) = 1 / size X := by
  rw [rate_prod]
  simp_rw [rate_point,avg_const]

end
end KWZ.Uniform
