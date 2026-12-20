module

public import Audit.CubicTuples

/-! Double counting in both directions for K₃,₃ and K₂,₃, retaining the prescribed order on each sort. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Cubic
open Finset SimpleGraph Rect
open scoped Classical
variable {W : Type*} [Fintype W] (J : Reln W)

def first := ∑ p, (fibre J p).card
def third := ∑ p, (fibre J p).card^3

theorem count_dual {A B : Type*} [Fintype A] [Fintype B]
    (U : A → Finset B) (V : B → Finset A)
    (h : ∀ a b, b ∈ U a ↔ a ∈ V b) : (∑ a, (U a).card) = ∑ b, (V b).card := by
  have hu : ∀ a, U a=univ.filter fun b => b ∈ U a := fun a => by ext; simp
  have hv : ∀ b, V b=univ.filter fun a => b ∈ U a := fun b => by ext; simp [h]
  calc
    _ = ∑ a, (univ.filter fun b => b ∈ U a).card := sum_congr rfl fun a _ => congrArg _ (hu a)
    _ = ∑ b, (univ.filter fun a => b ∈ U a).card := Count.exchange _ _ (fun b a => b ∈ U a)
    _ = _ := sum_congr rfl fun b _ => congrArg _ (hv b).symm

theorem first_eq : first J = ∑ i, (ordered (nb (rev J) i)).card :=
  count_dual _ _ (fun _ _ => fibre_entry J)

theorem first_bound {D : ℕ} (hd : ∀ i, deg (rev J) i ≤ D) :
    first J ≤ edges J * D^2 := by
  rw [first_eq,← edges_rev J,edges,sum_mul]
  apply sum_le_sum
  intro i _
  have hl : (ordered (nb (rev J) i)).card ≤ (full (nb (rev J) i)).card :=
    card_le_card (filter_subset _ _)
  rw [full_card,show ∀ x : ℕ, x^3=x*x^2 by intro;ring] at hl
  exact hl.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (hd i) _))

theorem flip3 (p v : Tri W) : p ∈ ordered (fibre (rev J) v) ↔ v ∈ ordered (fibre J p) := by
  simp only [in_ordered,in_full,in_fibre,rev]
  tauto

theorem flip2 (p : W × W) (v : Tri W) :
    v ∈ ordered (code J p) ↔ p ∈ (fibre (rev J) v).offDiag := by
  rcases p with ⟨x,y⟩
  simp only [in_ordered,in_full,in_code,mem_offDiag,in_fibre,rev]
  tauto

theorem pair_bound {D : ℕ} (hd : ∀ i, deg (rev J) i ≤ D) :
    cubic J ≤ 5*(third (rev J)+edges J*D^2) := by
  have he := count_dual (fun p => ordered (code J p)) (fun v => (fibre (rev J) v).offDiag) (flip2 J)
  simp_rw [ordered_card] at he
  have h₁ : (∑ v, (fibre (rev J) v).offDiag.card) ≤ third (rev J) := by
    apply sum_le_sum
    intro v _
    have hh := Count.offdiag_identity (fibre (rev J) v)
    by_cases hz : (fibre (rev J) v).card=0
    · simp [card_eq_zero.mp hz]
    · apply le_trans _ (Nat.pow_le_pow_right (Nat.pos_of_ne_zero hz) (by decide : 2 ≤ 3))
      omega
  have h₂ : paths J ≤ edges J*D^2 := by
    have h' := upper (rev J) hd
    rw [rev_rev,edges_rev] at h'
    exact (Nat.le_add_right _ _).trans (h'.trans (Nat.mul_le_mul_left _ (by rw [sq];exact Nat.le_mul_self _)))
  apply le_trans (sum_le_sum (s:=univ) (fun p _ => Count.cubic (code J p).card))
  rw [← mul_sum,sum_add_distrib,he]
  exact Nat.mul_le_mul_left _ (Nat.add_le_add h₁ h₂)

end Turaudit.Cubic
