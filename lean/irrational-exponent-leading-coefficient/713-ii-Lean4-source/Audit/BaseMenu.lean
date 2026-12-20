module

public import Audit.CycleCounts
public import Audit.SmallBase

/-! The menu at a possible witness consists of actual ordered incidences on a given dyadic band. Its weight counts paths exactly. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Subcritical
open Finset SimpleGraph Rect Cubic CycleGroup Pairing Filter PowScale
open scoped Classical
variable {W : Type*} [Fintype W] {H : Reln W} {G : SimpleGraph W}
    {x y w A : W} {a j K n R q L p : ℕ} {hn : R0.Legal n}

def lines (H : Reln W) (j : ℕ) (w : W) :=
  univ.filter (fun A => (w,A) ∈ band H j)

def menu (H : Reln W) (j : ℕ) (w : W) :=
  choices (lines H j w) (fun A => code H (w,A))

theorem in_lines : A ∈ lines H j w ↔ (w,A) ∈ band H j := by simp [lines]

theorem in_menu : (A,x) ∈ menu H j w ↔ (w,A) ∈ band H j ∧ x ∈ code H (w,A) := by
  rw [menu,mem_choices,in_lines]

theorem total (H : Reln W) (j : ℕ) :
    weight H j = ∑ w, (menu H j w).card := by
  have he : band H j = univ.filter (fun p => p ∈ band H j) := by ext; simp
  rw [weight,he,sum_filter,← univ_product_univ,sum_product]
  simp only [menu,card_choices,lines,sum_filter]

theorem width (H : Reln W) (w : W) (j : ℕ) :
    wall j*(lines H j w).card ≤ 2*(menu H j w).card := by
  rw [menu,card_choices,mul_sum,mul_comm (wall j),← smul_eq_mul,← sum_const]
  exact sum_le_sum fun _ hy => (band_range (in_lines.mp hy)).2

theorem two (hj : 0<j) (H : Reln W) (w : W) :
    2*(lines H j w).card ≤ (menu H j w).card := by
  rw [menu,card_choices,mul_comm 2,← smul_eq_mul,← sum_const]
  apply sum_le_sum
  intro A ha
  exact (Nat.log_pos_iff.mp
    (show 0 < idx H (w,A) from hj.trans_eq (mem_band.mp (in_lines.mp ha)).2.symm)).1

end Turaudit.Subcritical
