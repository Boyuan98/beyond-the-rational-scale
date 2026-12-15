import KWZ.Equidist

/-! # Exact counting for a prescribed pattern on a finite set -/
namespace KWZ.Uniform
open Finset Codegree Transition
open scoped Classical
noncomputable section
variable {X Y : Type*} [Fintype X] [Fintype Y]

lemma rate_split (p : X → Prop) (q : Y → Prop) :
    rate (fun z : X × Y => p z.1 ∧ q z.2) = rate p * rate q := by
  rw [rate,num_prod,size_prod,rate,rate,div_mul_div_comm]

lemma rate_guard (p : Prop) (q : X → Prop) :
    rate (fun x => p ∧ q x) = pay p (rate q) := by
  by_cases hp : p
  · simp [hp]
  · simp [hp,rate_false]

lemma avg_order {f g : X → ℝ} (h : ∀ x, f x ≤ g x) : avg f ≤ avg g :=
  div_le_div_of_nonneg_right (sum_le_sum fun x _ => h x) (size_nn _)

lemma avg_scale (a : ℝ) (f : X → ℝ) :
    avg (fun x => a * f x) = a * avg f := by rw [avg,avg,← mul_sum,mul_div_assoc]

lemma rate_order {p q : X × Y → Prop} (h : ∀ x, rate (fun y => p (x,y)) ≤
    rate (fun y => q (x,y))) : rate p ≤ rate q := by
  rw [rate_prod,rate_prod q]
  exact avg_order h

lemma color_prob (s : Finset X) (d : X → Bool) :
    rate (fun c : X → Bool => ∀ x ∈ s, d x = c x) = 1/2^#s := by
  induction s using Finset.induction_on with
  | empty => simp [rate_true]
  | @insert a s ha ih =>
    have hw : (fun t : Bool × (X → Bool) =>
        ∀ x ∈ insert a s, d x = Function.update t.2 a t.1 x) =
        (fun t => d a = t.1 ∧ ∀ x ∈ s, d x = t.2 x) := by
      ext t
      rw [forall_mem_insert,Function.update_self]
      apply and_congr_right
      intro _
      apply forall_congr'
      intro x
      apply forall_congr'
      intro hx
      rw [Function.update_of_ne (show x ≠ a from fun h => ha (h ▸ hx))]
    rw [rate_fresh a,← rate_prod (fun t : Bool × (X → Bool) =>
      ∀ x ∈ insert a s, d x = Function.update t.2 a t.1 x),hw,
      rate_split (fun b => d a = b) (fun c : X → Bool => ∀ x ∈ s, d x = c x),ih,rate_point]
    rw [card_insert_of_notMem ha,pow_succ,show size Bool = 2 by simp [size]]
    ring

lemma color_select [Nonempty Y] {P : Y → Prop} (s : Y → Finset X) (d : Y → X → Bool)
    {b : ℕ} (hc : ∀ y, #(s y) ≤ b) {ε : ℝ} (h : ε < rate P) :
    ∃ c : X → Bool, ε < 2^b * rate (fun y => P y ∧ ∀ x ∈ s y, d y x = c x) := by
  let test := fun t : Y × (X → Bool) => P t.1 ∧ ∀ x ∈ s t.1, d t.1 x = t.2 x
  have hm : rate P ≤ 2^b * rate test := by
    rw [rate_prod test,← avg_scale]
    apply avg_order (f := fun y => pay (P y) 1)
    intro y
    change _ ≤ 2^b * rate (fun c : X → Bool => P y ∧ ∀ x ∈ s y, d y x = c x)
    rw [rate_guard,color_prob]
    by_cases hp : P y
    · rw [pay_yes hp,pay_yes hp,← mul_div_assoc,mul_one,le_div_iff₀ (by positivity),one_mul]
      exact pow_le_pow_right₀ (by norm_num) (hc y)
    · simp [hp]
  rw [← rate_equiv (Equiv.prodComm (X → Bool) Y),rate_prod,← avg_scale] at hm
  by_contra! hn
  exact h.not_ge (hm.trans (avg_bound hn))

end
end KWZ.Uniform
