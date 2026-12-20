module

public import Audit.TableScale

/-! A common supply of many lines for both tables, obtained from actual incidence counts. -/
@[expose] public section
set_option autoImplicit false
set_option exponentiation.threshold 50000
noncomputable section
namespace Turaudit.Boards
open SimpleGraph Finset Pairing Low FinCount
open scoped Classical
variable {W : Type*} [Fintype W] {G : SimpleGraph W} {D d q : ℕ}
variable {s : UnitScale}

theorem Data.pencil (h : Data s G q) :
    ∃ P : Pencil G q, s.M 2 1918 ≤ P.J.card := by
  obtain ⟨P,hP⟩ := pencil_exists h.upper ((s.pos _ _).trans_le h.neat_lower)
  refine ⟨P,s.cancel 5 5030 ?_⟩
  rw [s.mul]
  apply (h.neat_lower.trans hP).trans
  apply Nat.mul_le_mul_right
  refine (Nat.mul_le_mul_right _ h.vertices).trans ?_
  rw [s.pow,s.mul]

theorem Data.pair_lower (h : Data s G q) {P : Pencil G q} (hp : s.M 2 1918 ≤ P.J.card) :
    s.M 3 2917 ≤ P.pairs.card := by
  have hd : ∀ x, s.M 1 999 + 3*q ≤ G.degree x := by
    intro x
    apply le_trans _ (h.lower x)
    have he : 3*q ≤ s.M 1 999 :=
      (Nat.mul_le_mul_left _ h.small).trans (s.step _ (by decide) (by decide))
    have hf : 2*s.M 1 999 ≤ s.M 1 1000 := s.step _ (by decide) (by decide)
    omega
  refine le_trans ?_ (P.pair_count hd)
  refine le_trans ?_ (Nat.mul_le_mul_right _ hp)
  rw [s.mul]

theorem Data.meeting_lower (h : Data s G q) {P : Pencil G q} (hp : s.M 2 1918 ≤ P.J.card) :
    s.M 4 3821 ≤ P.meetings.card := by
  have hk : s.M 4 3822 ≤ P.meetings.card + (paths G 2).card := by
    apply s.cancel 2 2012
    have hc := (Nat.pow_le_pow_left (h.pair_lower hp) 2).trans P.meet_count
    rw [s.pow] at hc
    rw [s.mul]
    exact hc.trans (Nat.mul_le_mul_right _ h.vertices)
  have ht : 2*s.M 4 3821 ≤ s.M 4 3822 := s.step _ (by decide) (by decide)
  have he : (paths G 2).card ≤ s.M 4 3821 := h.mass.trans (s.mono _ (by decide))
  omega

theorem Data.four_axes (h : Data s G q) :
    ∃ (P : Pencil G q) (B : Fourth P), s.M 2 1809 ≤ B.pool.card := by
  obtain ⟨P,hp⟩ := h.pencil
  obtain ⟨B,hb⟩ := P.fourth (card_pos.mp ((s.pos _ _).trans_le hp))
  refine ⟨P,B,s.cancel 2 2012 ?_⟩
  rw [s.mul]
  exact ((h.meeting_lower hp).trans hb).trans
    (Nat.mul_le_mul_right _ ((card_le_univ P.J).trans h.vertices))

end Turaudit.Boards
