module

public import Audit.CubicLocal
public import Audit.CubicExchange

/-! After interchanging the sides, a blocked base costs at most 3K times a square. Low codegrees cost at most q² times the first moment. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Cubic
open Finset SimpleGraph Rect
open scoped Classical
variable {W : Type*} [Fintype W] {n : ℕ} (hn : R0.Legal n)
    (G : SimpleGraph W) (K q : ℕ) (J : Reln W)

omit [Fintype W] in
theorem touch_count (S B : Finset W) :
    ((ordered S).filter (touches B)).card ≤ 3*B.card*S.card^2 := by
  have he : (ordered S).filter (touches B) ⊆
      (B ×ˢ S ×ˢ S) ∪ (S ×ˢ B ×ˢ S) ∪ (S ×ˢ S ×ˢ B) := by
    intro v hv
    obtain ⟨hs,i,hi⟩ := mem_filter.mp hv
    obtain ⟨ha,hb,hc⟩ := (in_full S).mp ((in_ordered S).mp hs).1
    fin_cases i
    · exact mem_union_left _ (mem_union_left _ (mem_product.mpr
        ⟨hi,mem_product.mpr ⟨hb,hc⟩⟩))
    · exact mem_union_left _ (mem_union_right _ (mem_product.mpr
        ⟨ha,mem_product.mpr ⟨hi,hc⟩⟩))
    · exact mem_union_right _ (mem_product.mpr ⟨ha,mem_product.mpr ⟨hb,hi⟩⟩)
  apply le_trans ((card_le_card he).trans (card_union_le _ _))
  apply le_trans (Nat.add_le_add_right (card_union_le _ _) _)
  simp only [card_product]
  exact le_of_eq (by ring)

def charged (p : Tri W) := (ordered (fibre J p)).filter fun v =>
  (fibre J p).card < q ∨ touches (block hn G K p) v

theorem charge (p : Tri W) : (charged hn G K q J p).card ≤
    q^2*(fibre J p).card + 3*K*(fibre J p).card^2 := by
  by_cases h : (fibre J p).card < q
  · have hh : charged hn G K q J p ⊆ full (fibre J p) :=
      (filter_subset _ _).trans (filter_subset _ _)
    apply le_trans (card_le_card hh)
    rw [full_card,pow_succ]
    exact le_trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left h.le _)) (Nat.le_add_right _ _)
  · have he : charged hn G K q J p = (ordered (fibre J p)).filter (touches (block hn G K p)) := by
      ext
      simp only [charged,mem_filter,h,false_or]
    have hb : (block hn G K p).card ≤ K := stops_small _
    rw [he]
    exact (touch_count _ _).trans ((Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hb)).trans
      (Nat.le_add_left _ _))

def second := ∑ p, (fibre J p).card^2

theorem charges : (∑ v, (exceptional hn G K q J v).card) ≤
    q^2*first J+3*K*second J := by
  have eq := count_dual (exceptional hn G K q J) (charged hn G K q J) (by
    intro v p
    simp only [exceptional,charged,mem_filter,flip3])
  rw [eq,first,second,mul_sum,mul_sum,← sum_add_distrib]
  exact sum_le_sum (fun p _ => charge hn G K q J p)

theorem absorb (m : ℕ) : 2*m*second J ≤ third J + m^2*first J := by
  rw [second,third,first,mul_sum,mul_sum,← sum_add_distrib]
  apply sum_le_sum
  intro p _
  generalize (fibre J p).card = x
  have ht : 2*m*x ≤ x^2+m^2 := by
    exact_mod_cast (show (2:ℤ)*m*x ≤ (x:ℤ)^2+(m:ℤ)^2 from by nlinarith [sq_nonneg ((x:ℤ)-m)])
  nlinarith [Nat.mul_le_mul_right x ht]

end Turaudit.Cubic
