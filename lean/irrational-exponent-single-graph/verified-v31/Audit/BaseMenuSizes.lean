module

public import Audit.BaseMenu

/-! Bounds at one witness using only the two degree caps. Coordinates follow the convention (base line, point). -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Subcritical
open Finset SimpleGraph Rect Cubic CycleGroup Pairing Filter PowScale
open scoped Classical
variable {W : Type*} [Fintype W] {H : Reln W} {G : SimpleGraph W}
    {x y w A : W} {a j K n R q L p : ℕ} {hn : R0.Legal n}

structure Data (G : SimpleGraph W) (H : Reln W) (j R : ℕ) : Prop where
  inside : Inside G H
  degree : ∀ u, G.degree u ≤ R
  depth : 0<j

theorem Data.left (h : Data G H j R) (w : W) : (nb H w).card ≤ R :=
  (h.inside.degree w).trans (h.degree w)

theorem Data.right (h : Data G H j R) (w : W) : (nb (rev H) w).card ≤ R :=
  (h.inside.dual.degree w).trans (h.degree w)

theorem Data.size (h : Data G H j R) (w : W) : (menu H j w).card ≤ R^2 := by
  apply le_trans _ (show (nb H w).card*R ≤ R^2 by rw [sq];exact Nat.mul_le_mul_right _ (h.left w))
  apply FinCount.upper (f:=Prod.snd)
  · rintro ⟨A,x⟩ he
    exact (in_nb H).mpr ((in_code H).mp (in_menu.mp he).2).2.1
  · intro x _
    apply le_trans _ (h.right x)
    apply card_le_card_of_injOn Prod.fst
    · rintro ⟨A,y⟩ hh
      obtain ⟨he,rfl⟩ := FinCount.mem.mp hh
      exact (in_nb _).mpr ((in_code H).mp (in_menu.mp he).2).2.2
    · exact fun _ he _ hf hx => Prod.ext hx ((FinCount.mem.mp he).2.trans (FinCount.mem.mp hf).2.symm)

def poolCap (j R : ℕ) := 2*R^2/wall j

theorem Data.pool (h : Data G H j R) (w : W) : (lines H j w).card ≤ poolCap j R := by
  apply (Nat.le_div_iff_mul_le (wall_pos _)).mpr
  rw [mul_comm]
  exact (width _ _ _).trans (Nat.mul_le_mul_left _ (h.size w))

theorem cap_product (j R : ℕ) : wall j*poolCap j R ≤ 2*R^2 := Nat.mul_div_le _ _

theorem Data.support (h : Data G H j R) (w : W) :
    (univ.image (Pick.x (menu H j w))).card ≤ R := by
  apply le_trans _ (h.left w)
  apply card_le_card
  intro x hx
  obtain ⟨⟨⟨A,x⟩,he⟩,_,rfl⟩ := mem_image.mp hx
  exact (in_nb H).mpr ((in_code H).mp (in_menu.mp he).2).2.1

end Turaudit.Subcritical
