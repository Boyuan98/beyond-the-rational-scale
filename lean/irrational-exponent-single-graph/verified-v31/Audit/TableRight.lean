module

public import Audit.TableRows

/-! Drop small right fibres once, before assigning the two colours of table. This keeps a large common right domain. -/
@[expose] public section
set_option autoImplicit false
set_option exponentiation.threshold 50000
noncomputable section
namespace Turaudit.Boards
open SimpleGraph Finset Pairing Low FinCount
open scoped Classical
variable {W : Type*} [Fintype W] {G : SimpleGraph W} {D d q : ℕ}
variable {P : Pencil G q} {j l z : W} {i t : Fin 3}
variable {B : Fourth P}
variable {s : UnitScale} {x y a b : W} {S U : Finset W}

def Fourth.rich (B : Fourth P) (t : ℕ) :=
  (G.neighborFinset (P.axis 1)).filter fun x => t ≤ (P.row B.pool x).card

theorem Fourth.trim (B : Fourth P) (hd : ∀ z, G.degree z ≤ D) (r : ℕ) :
    B.pool.card ≤ (B.rich r).card*D + D*r := by
  let V := G.neighborFinset (P.axis 1)
  let f := fun x => (P.row B.pool x).card
  let p := fun x => r ≤ f x
  have hh : B.pool.card = ∑ x ∈ V, f x :=
    FinCount.split (fun _ hj => P.in_right (B.sub hj))
  rw [hh,← sum_filter_add_sum_filter_not V p]
  apply Nat.add_le_add
  · exact sum_le_card_nsmul _ _ _ (fun x _ => (P.row_upper B.sub x).trans (hd _))
  refine le_trans (show _ ≤ (V.filter (fun x => ¬p x)).card*r from
    sum_le_card_nsmul _ _ _ (fun _ h => (lt_of_not_ge (mem_filter.mp h).2).le)) ?_
  apply Nat.mul_le_mul_right
  exact (card_filter_le _ _).trans ((G.card_neighborFinset_eq_degree _).le.trans (hd _))

theorem Data.right (h : Data s G q) (hb : s.M 2 1809 ≤ B.pool.card) :
    s.M 1 802 ≤ (B.rich (s.M 1 802)).card := by
  have ha := hb.trans (B.trim h.upper (s.M 1 802))
  have hh : 2*s.M 2 1808 ≤ s.M 2 1809 := s.step _ (by decide) (by decide)
  have he : s.M 1 1006 * s.M 1 802 = s.M 2 1808 := by rw [s.mul]
  rw [he,mul_comm _ (s.M 1 1006)] at ha
  apply s.cancel 1 1006
  rw [he]
  omega

end Turaudit.Boards
