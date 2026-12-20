module

public import Audit.MatchBook

/-! Check all hypotheses of the finite matching lemma on the actual table. Rejected pairs only reduce colour costs and partner multiplicities. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Matching
open Finset Pairing Transport
open scoped Classical
open SimpleGraph Real Boards
variable {W : Type*} [Fintype W] {G : SimpleGraph W} {q K m : ℕ}
    {s : UnitScale} {T : Tables s G q} {i : Bool} {N θ b₀ : ℝ}
    {V : Finset W} {x y z : ↥V × ↥V} {E : Finset (↥V × ↥V)} {w : Spell W}

theorem book_sub (T : Tables s G q) (K : ℕ) (N : ℝ) (V : Finset W) (i : Bool)
    (p : ↥V × ↥V) : book T K N V i p ⊆ words T i p.1.val p.2.val :=
  fun _ hw => (book_iff.mp hw).1

theorem pair_bound {A : Type*} [Fintype A] (I : Finset (A × A)) {H : ℝ}
    (hv : (Fintype.card A:ℝ) ≤ H) : (I.card:ℝ) ≤ H^2 := by
  apply le_trans (Nat.cast_le.mpr (card_le_univ I))
  rw [Fintype.card_prod,Nat.cast_mul,← sq]
  exact pow_le_pow_left₀ (Nat.cast_nonneg _) hv 2

theorem Window.control (h : Window N θ K) (hb : Bounds N b₀ T) (hv : V ⊆ T.V)
    (E : Finset (↥V × ↥V)) (i : Bool) : Control (book T K N V i) E (topSize N θ) := by
  have hh : 0 ≤ high N := rpow_nonneg h.pos.le _
  have hp := h.value hb hv
  refine ⟨rpow_pos_of_pos h.pos _,pair_bound E hp,?_,?_,?_,?_⟩
  · have hl : E.biUnion (book T K N V i) ⊆ stock T i := by
      intro w hw
      obtain ⟨x,_,hx⟩ := mem_biUnion.mp hw
      exact in_stock (book_iff.mp hx).1
    exact (Nat.cast_le.mpr (card_le_card hl)).trans
      ((stock_limit hb i).trans (pow_le_pow_left₀ hh h.top_le 4))
  · intro x _
    apply le_trans (Nat.cast_le.mpr ((card_le_card (book_sub T K N V i x)).trans
      (per_pair T i _ _)))
    rw [Nat.cast_mul,Nat.cast_mul]
    apply le_trans _ (pow_le_pow_left₀ hh h.top_le 3)
    rw [show (high N)^3=high N*(high N*high N) by ring]
    exact mul_le_mul (hb.index _) (mul_le_mul (hb.index _) (hb.index _) (Nat.cast_nonneg _) hh)
      (by positivity) hh
  · exact fun w => (Nat.cast_le.mpr (matched T K N E i w).bound).trans hp
  · intro x _ S
    have hi := card_le_card (filter_subset_filter (hits S) (book_sub T K N V i x))
    exact (Nat.cast_le.mpr hi).trans ((colour_real hb i _ _ (le_refl S.card)).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hh h.top_le 2) (by positivity)))

end Turaudit.Matching
