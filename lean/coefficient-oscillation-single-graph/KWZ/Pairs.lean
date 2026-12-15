import KWZ.Transition
import KWZ.Incidence

/-!
# Ordered pairs and codegrees
Both orientations are kept throughout. A diagonal pair is explicitly
excluded in incidence counts but included in the second moment.
-/
namespace KWZ.Codegree
open SimpleGraph Finset Transition
open scoped Classical
noncomputable section

variable {X Y : Type*} [Fintype X] [Fintype Y]

def num (p : X → Prop) := ∑ x, pay (p x) 1

lemma num_eq (p : X → Prop) : num p = (#(univ.filter p) : ℝ) := by
  simp [num,pay]

lemma num_sum (p : X → Prop) (c : ℝ) : (∑ x, pay (p x) c) = num p * c := by
  simp only [num,sum_mul,← pay_mul,one_mul]

lemma num_cost (p : X → Prop) : num p = (Stability.err (fun x => ¬p x) : ℝ) := by
  unfold num Stability.err
  rw [Nat.cast_sum]
  apply sum_congr rfl
  intro x _
  by_cases h : p x <;> simp [h,pay,Stability.cost]

lemma num_nn (p : X → Prop) : 0 ≤ num p := by rw [num_eq]; exact Nat.cast_nonneg _

lemma num_mono {p q : X → Prop} (hp : ∀ x, p x → q x) : num p ≤ num q :=
  sum_le_sum fun x _ => pay_mono (hp x) zero_le_one

lemma num_or (p q : X → Prop) : num (fun x => p x ∨ q x) ≤ num p + num q := by
  unfold num
  rw [← sum_add_distrib]
  exact sum_le_sum fun _ _ => pay_union _ _ zero_le_one

lemma num_prod (p : X → Prop) (q : Y → Prop) :
    num (fun z : X × Y => p z.1 ∧ q z.2) = num p * num q := by
  unfold num
  rw [Fintype.sum_prod_type,sum_mul]
  apply sum_congr rfl
  intro x _
  rw [mul_sum]
  apply sum_congr rfl
  intro y _
  by_cases h : p x <;> simp [h,pay]

lemma num_one {p : X → Prop} {x : X} (hp : p x) : 1 ≤ num p := by
  have h := single_le_sum (f := fun y => pay (p y) 1) (fun _ _ => pay_nonneg _ zero_le_one)
    (mem_univ x)
  simpa only [pay_yes hp,num] using h

lemma pay_and (p q : Prop) (c : ℝ) : pay (p ∧ q) c = pay p (pay q c) := by
  by_cases h : p <;> simp [pay,h]

lemma pay_test {p : Prop} {a b : ℝ} (ha : 0 ≤ b) (h : p → a ≤ b) : pay p a ≤ b := by
  by_cases hp : p
  · rw [pay_yes hp]; exact h hp
  · rw [pay_no hp]; exact ha

lemma pay_scale {p : Prop} {a b : ℝ} (h : p → a ≤ b) : pay p a ≤ pay p b := by
  by_cases hp : p
  · simp [pay,hp,h hp]
  · simp [pay,hp]

def Live (p : X × X) := p.1 ≠ p.2

def joined (G : SimpleGraph X) (p q : X × X) :=
  Live p ∧ Live q ∧ Stability.common G p.1 q ∧ Stability.common G p.2 q

def S (G : SimpleGraph X) (p : X × X) : Finset X :=
  univ.filter (fun x => Stability.common G x p)

def r (G : SimpleGraph X) (p : X × X) := num (fun x => Stability.common G x p)

def deg (G : SimpleGraph X) (v : X) := num (G.Adj v)

def Cap (G : SimpleGraph X) (D : ℝ) := ∀ x, deg G x ≤ D

variable (G : SimpleGraph X)

omit [Fintype X] in
lemma join_flip (p q : X × X) : joined G p q ↔ joined G q p := by
  unfold joined Stability.common
  simp only [G.adj_comm (u := p.1) (v := q.1),G.adj_comm (u := p.1) (v := q.2),
    G.adj_comm (u := p.2) (v := q.1),G.adj_comm (u := p.2) (v := q.2)]
  tauto

lemma r_nat (p : X × X) : r G p = (Stability.coCount G p : ℝ) :=
  num_cost _

lemma r_card (p : X × X) : r G p = (#(S G p) : ℝ) := num_eq _

lemma mem_S (v : X) (p : X × X) : v ∈ S G p ↔ Stability.common G v p := by
  simp [S]

lemma deg_nat [DecidableRel G.Adj] (x : X) : deg G x = G.degree x := by
  rw [deg,num_eq,← card_neighborFinset_eq_degree]
  congr 2
  ext y
  simp

lemma r_nn (p : X × X) : 0 ≤ r G p := num_nn _
lemma deg_nn (x : X) : 0 ≤ deg G x := num_nn _

lemma r_swap (x y : X) : r G (x,y) = r G (y,x) := by
  simp only [r,num,Stability.common,and_comm]

lemma diagonal (x : X) : r G (x,x) = deg G x := by
  simp only [r,deg,num,Stability.common,and_self,G.adj_comm (v := x)]

lemma r_le_deg (p : X × X) : r G p ≤ deg G p.1 :=
  num_mono fun _ hx => hx.1.symm

lemma paths (x : X) : num (fun p : X × X => Stability.common G x p) = deg G x ^ 2 := by
  rw [sq]
  exact num_prod (G.Adj x) (G.Adj x)

lemma path_total : ∑ p, r G p = ∑ x, deg G x ^ 2 := by
  unfold r num
  rw [sum_comm]
  exact sum_congr rfl fun x _ => paths G x

lemma path_cap {D : ℝ} (h : Cap G D) : ∑ p, r G p ≤ (Fintype.card X:ℝ) * D^2 := by
  rw [path_total]
  have hb := sum_le_sum (s := univ) fun x _ => pow_le_pow_left₀ (deg_nn G x) (h x) 2
  simpa only [sum_const,card_univ,nsmul_eq_mul] using hb

lemma joined_num {p : X × X} (hp : Live p) :
    num (joined G p) + r G p = r G p ^ 2 := by
  let c := fun x => Stability.common G x p
  have hf : (fun q => joined G p q) =
      fun q : X × X => q.1 ≠ q.2 ∧ c q.1 ∧ c q.2 := by
    funext q
    rw [join_flip,joined]
    rw [and_iff_right hp]
    rfl
  have he : num (fun q : X × X => q.1 = q.2 ∧ c q.1 ∧ c q.2) = r G p := by
    unfold num
    rw [Fintype.sum_prod_type]
    apply sum_congr rfl
    intro x _
    rw [sum_eq_single x]
    · simp [c]
    · intro b _ hb
      simp [Ne.symm hb]
    · simp
  rw [sq, show r G p * r G p = num (fun q : X × X => c q.1 ∧ c q.2)
      from (num_prod c c).symm,← he]
  change num (fun q => joined G p q) + _ = _
  rw [hf]
  unfold num
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro q _
  by_cases hq : q.1 = q.2 <;> simp [hq]

lemma joined_le (p : X × X) : num (joined G p) ≤ r G p ^ 2 := by
  let c := fun x => Stability.common G x p
  have he : num (fun q : X × X => c q.1 ∧ c q.2) = r G p ^ 2 := by rw [sq]; exact num_prod c c
  rw [← he]
  apply num_mono
  intro q hq
  exact ((join_flip _ _ _).mp hq).2.2

end
end KWZ.Codegree
