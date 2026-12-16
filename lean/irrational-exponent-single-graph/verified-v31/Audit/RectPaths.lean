module

public import Audit.RectBase

/-! Ordered two-paths and four-cycles in both directions. The diagonal is paid exactly. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Rect
open Finset SimpleGraph
open scoped Classical
variable {W : Type*} [Fintype W] (J : Reln W)

theorem paths_rev : paths (rev J) = ∑ x, (nb J x).offDiag.card := by
  have eq : ∀ x, (univ.filter fun p : W × W => p.1 ≠ p.2 ∧ J x p.1 ∧ J x p.2) =
      (nb J x).offDiag := by
    intro x
    ext ⟨a,b⟩
    simp only [mem_filter,mem_univ,true_and,mem_offDiag,in_nb]
    tauto
  simp_rw [← eq]
  exact Count.exchange univ univ (fun x (p : W × W) => p.1 ≠ p.2 ∧ J x p.1 ∧ J x p.2)

def quad (p q : W × W) := p.1 ≠ p.2 ∧ q.1 ≠ q.2 ∧
    J p.1 q.1 ∧ J p.1 q.2 ∧ J p.2 q.1 ∧ J p.2 q.2

theorem cycles_rev : cycles (rev J)=cycles J := by
  have ea : ∀ p, (code J p).offDiag = univ.filter (quad J p) := by
    intro p
    ext ⟨a,b⟩
    simp only [quad,mem_offDiag,code,mem_filter,mem_univ,true_and]
    tauto
  have eb : ∀ q, (code (rev J) q).offDiag = univ.filter (fun p => quad J p q) := by
    intro q
    ext ⟨a,b⟩
    simp only [mem_offDiag,code,mem_filter,mem_univ,true_and]
    simp only [quad,rev]
    tauto
  unfold cycles
  simp_rw [eb,ea]
  exact Count.exchange univ univ (quad J)

theorem squares : paths (rev J) + edges J = ∑ x, (deg J x)^2 := by
  rw [paths_rev,edges,← sum_add_distrib]
  exact sum_congr rfl fun x _ => Count.offdiag_identity (nb J x)

theorem lower : edges J ^ 2 ≤ order J * (paths (rev J) + edges J) := by
  rw [squares,edges_rows]
  apply sq_sum_le_card_mul_sum_sq.trans
  exact Nat.mul_le_mul_left _ (sum_le_sum_of_subset (subset_univ _))

theorem upper {d : ℕ} (h : ∀ x, deg J x ≤ d) :
    paths (rev J) + edges J ≤ edges J*d := by
  rw [squares,edges,sum_mul]
  exact sum_le_sum fun x _ => by rw [sq];exact Nat.mul_le_mul_left _ (h x)

theorem holder : paths J ^ 3 ≤ order J ^ 4 * cubic J := by
  have hp : paths J = ∑ p ∈ support2 J, (code J p).card :=
    (sum_subset (subset_univ _) (by intro p _ he; simp [code_eq_empty _ he])).symm
  have he : (support2 J).card ^ 2 = order J ^ 4 := by
    rw [support2,card_product,order]
    ring
  rw [hp,← he]
  exact (pow_sum_le_card_mul_sum_pow (s:=support2 J) (f:=fun p => (code J p).card)
    (fun _ _ => Nat.zero_le _) 2).trans
    (Nat.mul_le_mul_left _ (sum_le_sum_of_subset (subset_univ _)))

theorem cauchy : cycles J ^ 2 ≤ paths J * cubic J := Count.cycles _ _

def excess (a : ℕ) := ∑ p with a < (code J p).card, (code J p).card
theorem excess_le (a : ℕ) : a * excess J a ≤ cycles J := Count.tail_cycles _ _ _

def thin (a : ℕ) (x y : W) := if (code J (x,y)).card ≤ a then code J (x,y) else ∅

theorem thin_le (a : ℕ) (x y : W) : (thin J a x y).card ≤ a := by
  unfold thin
  split
  · assumption
  · simp

theorem in_thin {x y i : W} {a : ℕ} : i ∈ thin J a x y ↔
    (code J (x,y)).card ≤ a ∧ x≠y ∧ J x i ∧ J y i := by
  by_cases h : (code J (x,y)).card ≤ a <;> simp [thin,h,in_code]

end Turaudit.Rect
