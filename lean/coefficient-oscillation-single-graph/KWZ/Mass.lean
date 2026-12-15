import KWZ.Embed

/-! # Nonnegative weighted counts for the transition argument -/
namespace KWZ.Transition
open SimpleGraph Finset KWZ.Walk
open scoped Classical
noncomputable section

def pay (p : Prop) (r : ℝ) := if p then r else 0

@[simp] lemma pay_true (r : ℝ) : pay True r = r := if_pos trivial
@[simp] lemma pay_false (r : ℝ) : pay False r = 0 := if_neg not_false
@[simp] lemma pay_zero (p : Prop) : pay p 0 = 0 := by simp [pay]

lemma pay_yes {p : Prop} (hp : p) (r : ℝ) : pay p r = r := if_pos hp
lemma pay_no {p : Prop} (hp : ¬p) (r : ℝ) : pay p r = 0 := if_neg hp

lemma pay_nonneg (p : Prop) {r : ℝ} (hr : 0 ≤ r) : 0 ≤ pay p r := by
  unfold pay
  split <;> simp [hr]

lemma pay_le (p : Prop) {r : ℝ} (hr : 0 ≤ r) : pay p r ≤ r := by
  unfold pay
  split <;> simp [hr]

lemma pay_mono {p q : Prop} {r : ℝ} (h : p → q) (hr : 0 ≤ r) : pay p r ≤ pay q r := by
  by_cases hp : p
  · rw [pay_yes hp,pay_yes (h hp)]
  · rw [pay_no hp]; exact pay_nonneg _ hr

lemma pay_union (p q : Prop) {r : ℝ} (hr : 0 ≤ r) :
    pay (p ∨ q) r ≤ pay p r + pay q r := by
  by_cases hp : p <;> by_cases hq : q <;> simp [pay,hp,hq,hr]

lemma pay_split (p : Prop) (r : ℝ) : r = pay p r + pay (¬p) r := by
  by_cases hp : p <;> simp [pay,hp]

lemma pay_mul (p : Prop) (u v : ℝ) : pay p (u*v) = pay p u * v := by
  by_cases hp : p <;> simp [pay,hp]

lemma mul_pay (p : Prop) (u v : ℝ) : pay p (u*v) = u * pay p v := by
  by_cases hp : p <;> simp [pay,hp]

lemma pay_add (p : Prop) (u v : ℝ) : pay p (u+v) = pay p u + pay p v := by
  by_cases hp : p <;> simp [pay,hp]

lemma pay_sum {I : Type*} (p : Prop) (S : Finset I) (f : I → ℝ) :
    pay p (∑ i ∈ S, f i) = ∑ i ∈ S, pay p (f i) := by
  by_cases hp : p <;> simp [pay,hp]

lemma pay_choose {I : Type*} [Fintype I] (a : I) (f : I → ℝ) :
    ∑ i, pay (a = i) (f i) = f a := by
  rw [sum_eq_single a]
  · exact pay_yes rfl _
  · intro i _ h
    exact pay_no (Ne.symm h) _
  · simp

variable {X : Type*} [Fintype X] {G : SimpleGraph X} {w : Weight X} {T U : ℝ}

def mass (w : Weight X) (b x : X) := ∑ u, ∑ p, w b x u p

def total (w : Weight X) := ∑ b, ∑ x, mass w b x

def part (w : Weight X) (b x : X) (P : X → Extra X → Prop) :=
  ∑ u, ∑ p, pay (P u p) (w b x u p)

def wit (a : X) (_ : X) (p : Extra X) := a = p.1.1 ∨ a = p.1.2
def port (a u : X) (p : Extra X) := a = u ∨ a = p.2

structure Limits (G : SimpleGraph X) (w : Weight X) (T U : ℝ) : Prop
    extends Sound G w where
  ht : 0 < T
  hu : 1 ≤ U
  cap : ∀ b x, mass w b x ≤ 8
  fixedB : ∀ a b, ∑ x, part w b x (wit a) ≤ 8 * U
  fixedX : ∀ a x, ∑ b, part w b x (wit a) ≤ 8 * U
  ends : (∀ a b x, T * part w b x (port a) ≤ 8 * mass w b x) ∨
    (∀ a x, ∑ b, part w b x (port a) ≤ 8 * U)

lemma Sound.mass_nonneg (h : Sound G w) (b x : X) : 0 ≤ mass w b x :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => h.nn _ _ _ _

lemma Sound.total_nonneg (h : Sound G w) : 0 ≤ total w :=
  sum_nonneg fun b _ => sum_nonneg fun x _ => h.mass_nonneg b x

lemma Sound.part_nonneg (h : Sound G w) (b x : X) (P : X → Extra X → Prop) :
    0 ≤ part w b x P :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => pay_nonneg _ (h.nn _ _ _ _)

lemma part_fixed (w : Weight X) (b x : X) (p : Prop) :
    part w b x (fun _ _ => p) = pay p (mass w b x) := by
  simp only [part,mass,pay_sum]

lemma Sound.part_union (h : Sound G w) (b x : X) (p q : X → Extra X → Prop) :
    part w b x (fun u e => p u e ∨ q u e) ≤ part w b x p + part w b x q := by
  simp only [part,← sum_add_distrib]
  exact sum_le_sum fun _ _ => sum_le_sum fun _ _ => pay_union _ _ (h.nn _ _ _ _)

lemma Sound.part_rev (h : Sound G w) (a b : X) :
    ∑ y, part w b y (fun t _ => a = t) = mass w b a := by
  unfold part
  rw [sum_comm]
  simp_rw [← pay_sum,pay_choose]
  unfold mass
  exact sum_congr rfl fun y _ => sum_congr rfl fun q _ => h.rev _ _ _ _

lemma Limits.tail_cost (h : Limits G w T U) (a b : X) :
    ∑ y, part w b y (fun t q => a ∈ tailList y t q) ≤ 24 * U := by
  have he (y t : X) (q : Extra X) :
      a ∈ tailList y t q ↔ (a = y ∨ a = t) ∨ wit a t q := by
    simp [tailList,wit,or_assoc]
  simp_rw [he]
  have h₁ := sum_le_sum (s := univ) fun y _ =>
    h.part_union b y (fun t _ => a = y ∨ a = t) (wit a)
  have h₂ := sum_le_sum (s := univ) fun y _ =>
    h.part_union b y (fun _ _ => a = y) (fun t _ => a = t)
  rw [sum_add_distrib] at h₁ h₂
  simp_rw [part_fixed,pay_choose,h.part_rev] at h₂
  linarith only [h₁,h₂,h.fixedB a b,h.cap b a,h.hu]

lemma Limits.avoid_cost (h : Limits G w T U) (b : X) (L : List X) :
    ∑ y, part w b y (fun t q => ¬List.Disjoint L (tailList y t q)) ≤
      (L.length:ℝ) * (24 * U) := by
  induction L with
  | nil => simp [part,List.Disjoint]
  | cons a L ih =>
    have he (Q : List X) : ¬ List.Disjoint (a :: L) Q ↔ a ∈ Q ∨ ¬List.Disjoint L Q := by
      simp only [List.disjoint_cons_left]
      tauto
    simp_rw [he]
    have hm := sum_le_sum (s := univ) fun y _ =>
      h.part_union b y (fun t q => a ∈ tailList y t q)
        (fun t q => ¬List.Disjoint L (tailList y t q))
    rw [sum_add_distrib] at hm
    rw [List.length_cons,Nat.cast_add,Nat.cast_one]
    linarith only [hm,ih,h.tail_cost a b]

end
end KWZ.Transition
