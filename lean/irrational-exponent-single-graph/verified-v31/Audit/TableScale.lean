module

public import Audit.TableUnits

/-! Finite input bounds for the frame extraction. All counting losses are given explicitly, with no implicit constants. -/
@[expose] public section
set_option autoImplicit false
set_option exponentiation.threshold 50000
noncomputable section
namespace Turaudit.Boards
open SimpleGraph Finset Pairing Low FinCount
open scoped Classical
variable {W : Type*} [Fintype W] {G : SimpleGraph W} {D d q : ℕ}
variable {s : UnitScale}

structure Data (s : UnitScale) (G : SimpleGraph W) (q : ℕ) : Prop where
  lower : ∀ x, s.M 1 1000 ≤ G.degree x
  upper : ∀ x, G.degree x ≤ s.M 1 1006
  total : s.M 3 3000 ≤ 2*G.edgeFinset.card
  vertices : Fintype.card W ≤ s.M 2 2012
  mass : (paths G 2).card ≤ s.M 4 0
  load : (crowded G 2 q).card ≤ s.M 3 0
  small : q ≤ s.M 1 0

theorem Data.arm_lower (h : Data s G q) : s.M 5 4999 ≤ (arms G q).card := by
  have ha := arm_count (q:=q) h.lower h.upper
  have hh : s.M 5 5000 ≤ 2*G.edgeFinset.card*(s.M 1 1000*s.M 1 1000) := by
    refine le_trans ?_ (Nat.mul_le_mul_right _ h.total)
    rw [s.mul,s.mul]
  have hb : 2*(paths G 2).card*s.M 1 1006 ≤ s.M 5 4999 := by
    rw [mul_assoc]
    refine (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ h.mass)).trans ?_
    rw [s.mul]
    exact s.step _ (by decide) (by decide)
  have hc : (crowded G 2 q).card*(s.M 1 1006*s.M 1 1006) ≤ s.M 5 4999 := by
    refine (Nat.mul_le_mul_right _ h.load).trans ?_
    rw [s.mul,s.mul]
    exact s.mono _ (by decide)
  have ht : 3*s.M 5 4999 ≤ s.M 5 5000 := s.step _ (by decide) (by decide)
  omega

theorem Data.fan_lower (h : Data s G q) : s.M 7 6949 ≤ (fans G q).card := by
  apply s.cancel 8 8048
  calc
    _ = (s.M 5 4999)^3 := by rw [s.mul,s.pow]
    _ ≤ (arms G q).card^3 := Nat.pow_le_pow_left h.arm_lower _
    _ ≤ _ := fan_count
    _ ≤ _ := Nat.mul_le_mul_right _ ((Nat.pow_le_pow_left h.vertices 4).trans
      (by rw [s.pow]))

theorem Data.neat_lower (h : Data s G q) : s.M 7 6948 ≤ (neat G q).card := by
  have he : 9*((paths G 2).card*(Fintype.card W*s.M 1 1006)) ≤ s.M 7 6948 := by
    refine (Nat.mul_le_mul_left _ (Nat.mul_le_mul h.mass (Nat.mul_le_mul_right _ h.vertices))).trans ?_
    rw [s.mul,s.mul]
    exact s.step _ (by decide) (by decide)
  have ha := h.fan_lower.trans (neat_count h.upper)
  have hb : 2*s.M 7 6948 ≤ s.M 7 6949 := s.step _ (by decide) (by decide)
  omega

end Turaudit.Boards
