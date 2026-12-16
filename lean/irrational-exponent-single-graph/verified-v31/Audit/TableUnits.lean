module

public import Audit.TableAxes

/-! Integer units for the finite table argument. A single step in t absorbs all constant factors used below. No asymptotic comparison is built into the counting lemmas. -/
@[expose] public section
set_option autoImplicit false
set_option exponentiation.threshold 50000
noncomputable section
namespace Turaudit.Boards
open SimpleGraph Finset Pairing Low FinCount
open scoped Classical
structure UnitScale where
  u : ℕ
  t : ℕ
  room : t^10000 ≤ u
  gap : 256 ≤ t

variable (s : UnitScale) {i j d e c : ℕ}

def UnitScale.M (s : UnitScale) (d i : ℕ) := s.u^d*s.t^i

theorem UnitScale.tpos : 0 < s.t := (by decide : 0<256).trans_le s.gap

theorem UnitScale.upos : 0 < s.u := (pow_pos s.tpos _).trans_le s.room

theorem UnitScale.pos (d i : ℕ) : 0 < s.M d i := Nat.mul_pos (pow_pos s.upos _) (pow_pos s.tpos _)

theorem UnitScale.mul (d i e j : ℕ) : s.M d i * s.M e j = s.M (d+e) (i+j) := by
  unfold UnitScale.M
  rw [pow_add,pow_add]
  ring

theorem UnitScale.pow (d i r : ℕ) : (s.M d i)^r = s.M (d*r) (i*r) := by
  unfold UnitScale.M
  rw [mul_pow,pow_mul,pow_mul]

theorem UnitScale.mono (d : ℕ) (h : i≤j) : s.M d i ≤ s.M d j :=
  Nat.mul_le_mul_left _ (Nat.pow_le_pow_right s.tpos h)

theorem UnitScale.step (d : ℕ) (hc : c≤256) (h : i<j) :
    c*s.M d i ≤ s.M d j := by
  apply le_trans _ (s.mono d (show i+1≤j from h))
  unfold UnitScale.M
  rw [pow_succ,← mul_assoc (s.u^d) (s.t^i),mul_comm c]
  exact Nat.mul_le_mul_left _ (hc.trans s.gap)

theorem UnitScale.lift (d : ℕ) (h : i≤10000) : s.M d i ≤ s.M (d+1) 0 := by
  unfold UnitScale.M
  rw [pow_succ,pow_zero,mul_one]
  exact Nat.mul_le_mul_left _ ((Nat.pow_le_pow_right s.tpos h).trans s.room)

theorem UnitScale.cancel (d i : ℕ) {x y : ℕ} (h : s.M d i*x ≤ s.M d i*y) : x ≤ y :=
  Nat.le_of_mul_le_mul_left h (s.pos d i)

end Turaudit.Boards
