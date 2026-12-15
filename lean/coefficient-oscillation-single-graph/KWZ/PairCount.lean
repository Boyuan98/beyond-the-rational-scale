import KWZ.Mass

/-! # Counting all pairs and charging the discarded ones -/
namespace KWZ.Transition
open SimpleGraph Finset KWZ.Walk
open scoped Classical
noncomputable section
variable {X : Type*} [Fintype X] {G : SimpleGraph X} {w : Weight X} {T U : ℝ}

def firstEq (X : Type*) :
    ((X × X) × (X × X) × Payload X) ≃ (X × X × X × Extra X × X × X × Extra X) where
  toFun
    | ((x,y),(u,t),b,p,q) => (b,x,u,p,y,t,q)
  invFun
    | (b,x,u,p,y,t,q) => ((x,y),(u,t),b,p,q)
  left_inv _ := rfl
  right_inv _ := rfl

def localEq (X : Type*) :
    ((X × X) × Payload X) ≃ (X × X × Extra X × X × Extra X) where
  toFun
    | ((u,t),b,p,q) => (b,u,p,t,q)
  invFun
    | (b,u,p,t,q) => ((u,t),b,p,q)
  left_inv _ := rfl
  right_inv _ := rfl

lemma global_sum (F : Net (X × X) (Payload X)) :
    ∑ a, row F a = ∑ b, ∑ x, ∑ u, ∑ p, ∑ y, ∑ t, ∑ q, F (x,y) (u,t) (b,p,q) := by
  have h := (firstEq X).symm.sum_comp (fun a => F a.1 a.2.1 a.2.2)
  simpa only [Fintype.sum_prod_type,firstEq,Equiv.coe_fn_symm_mk,row] using h.symm

lemma local_sum (F : Net (X × X) (Payload X)) (x y : X) :
    row F (x,y) = ∑ b, ∑ u, ∑ p, ∑ t, ∑ q, F (x,y) (u,t) (b,p,q) := by
  have h := (localEq X).symm.sum_comp (fun a => F (x,y) a.1 a.2)
  simpa only [Fintype.sum_prod_type,localEq,Equiv.coe_fn_symm_mk,row] using h.symm

def raw (w : Weight X) (a : X × X) := ∑ b, mass w b a.1 * mass w b a.2

lemma raw_total (w : Weight X) :
    ∑ a, raw w a = ∑ b, (∑ x, mass w b x)^2 := by
  unfold raw
  rw [sum_comm]
  apply sum_congr rfl
  intro b _
  rw [sq,Fintype.sum_prod_type,sum_mul]
  simp only [mul_sum]

lemma raw_square (w : Weight X) :
    (total w)^2 ≤ (Fintype.card X : ℝ) * ∑ a, raw w a := by
  have hv := sum_mul_sq_le_sq_mul_sq univ (fun _ : X => (1:ℝ)) (fun b => ∑ x, mass w b x)
  rw [raw_total]
  simpa [total] using hv

lemma Limits.after_one (h : Limits G w T U) (b x u : X) (p : Extra X) :
    w b x u p * (∑ y, mass w b y) ≤
      (∑ y, ∑ t, ∑ q, paired w (x,y) (u,t) (b,p,q)) + w b x u p * (120*U) := by
  have hd := h.avoid_cost b (headList x u p)
  have hl : (headList x u p).length = 5 := rfl
  rw [hl] at hd
  have hh : ∑ y, part w b y (fun t q => ¬disjoint x u y t p q) ≤ 120*U := by
    change ∑ y, part w b y (fun t q => ¬List.Disjoint (headList x u p) (tailList y t q)) ≤ 120*U
    norm_num at hd
    linarith only [hd]
  apply le_trans _ (add_le_add le_rfl (mul_le_mul_of_nonneg_left hh (h.nn b x u p)))
  simp only [part,mass,mul_sum,← sum_add_distrib]
  apply sum_le_sum
  intro y _
  apply sum_le_sum
  intro t _
  apply sum_le_sum
  intro q _
  by_cases he : disjoint x u y t p q <;> simp [paired,pay,he]

lemma Limits.retained (h : Limits G w T U) :
    (∑ a, raw w a) ≤ (∑ a, row (paired w) a) + total w * (120*U) := by
  rw [raw_total,global_sum]
  unfold total
  rw [sum_mul,← sum_add_distrib]
  apply sum_le_sum
  intro b _
  rw [sq,sum_mul,sum_mul,← sum_add_distrib]
  apply sum_le_sum
  intro x _
  calc
    _ = ∑ u, ∑ p, w b x u p * (∑ y, mass w b y) := by
      unfold mass
      simp only [sum_mul]
    _ ≤ ∑ u, ∑ p, ((∑ y, ∑ t, ∑ q, paired w (x,y) (u,t) (b,p,q)) +
        w b x u p * (120*U)) :=
      sum_le_sum fun u _ => sum_le_sum fun p _ => h.after_one b x u p
    _ = _ := by simp only [sum_add_distrib,← sum_mul,mass]

end
end KWZ.Transition
