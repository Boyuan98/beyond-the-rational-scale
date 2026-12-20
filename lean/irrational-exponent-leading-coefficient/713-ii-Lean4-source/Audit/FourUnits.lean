module

public import Audit.FourSupply

/-! The cost of passing to a common right subset in one table is at most 206 steps of the integer scale. -/
@[expose] public section
set_option autoImplicit false
set_option exponentiation.threshold 50000
noncomputable section
namespace Turaudit.Boards
open SimpleGraph Finset Pairing Low FinCount
open scoped Classical
variable {W : Type*} {U : Latin W} {V X Y : Finset W} {x y z a b : W} {d D r t : ℕ}
variable {s : UnitScale}

theorem UnitScale.four_t (s : UnitScale) : 64*s.M 1 1006*(s.M 1 595+4) ≤ (s.M 1 801)^2 := by
  have ha : 4 ≤ s.M 1 595 :=
    (Nat.mul_le_mul_left 4 (s.pos 1 0)).trans (s.step _ (by decide) (by decide))
  have hb : s.M 1 595+4 ≤ 2*s.M 1 595 := by omega
  refine (Nat.mul_le_mul_left _ hb).trans ?_
  rw [show 64*s.M 1 1006*(2*s.M 1 595) = 128*(s.M 1 1006*s.M 1 595) by ring,
    s.mul,s.pow]
  exact s.step _ (by decide) (by decide)

theorem UnitScale.four_r (s : UnitScale) (i : ℕ) :
    4*s.M 1 1006*(2*(s.M 1 i+2)) ≤ s.M 1 (i+206) * s.M 1 801 := by
  have ha := s.pos 1 i
  have hb : 2*(s.M 1 i+2) ≤ 6*s.M 1 i := by omega
  refine (Nat.mul_le_mul_left _ hb).trans ?_
  rw [show 4*s.M 1 1006*(6*s.M 1 i) = 24*(s.M 1 1006*s.M 1 i) by ring,
    s.mul,s.mul]
  exact s.step _ (by decide) (by omega)

theorem UnitScale.four (s : UnitScale) (i : ℕ) (hu : U.left.card ≤ s.M 1 1006)
    (h : ∀ x ∈ X, s.M 1 801 ≤ (U.support x).card) (hx : s.M 1 (i+206) ≤ X.card) :
    ∃ Y ⊆ X, s.M 1 i ≤ Y.card ∧
      ∀ x ∈ Y, ∀ y ∈ Y, s.M 3 0 ≤ (U.roads X x y).card := by
  have hp := Nat.mul_pos ((s.pos _ _).trans_le hx) (s.pos 1 801)
  obtain ⟨Y,hy,hr,hh⟩ := Latin.supply hu h hp
    ((s.four_r i).trans (Nat.mul_le_mul_right _ hx)) s.four_t
  refine ⟨Y,hy,hr,fun x fx y fy => le_trans ?_ (hh x fx y fy)⟩
  rw [s.pow,s.mul]
  exact s.mono _ (Nat.zero_le _)

end Turaudit.Boards
