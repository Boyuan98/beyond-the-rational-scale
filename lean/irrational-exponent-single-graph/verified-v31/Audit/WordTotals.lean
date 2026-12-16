module

public import Audit.WordOffers

/-! Counts in real scalars and the same globally valid charge for every family of ordered pairs. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Transport
open SimpleGraph Finset Boards Wire Filter Real
open scoped Classical
variable {W : Type*} [Fintype W] {G : SimpleGraph W} {q K m : ℕ}
    {s : UnitScale} {T : Tables s G q} {i : Bool} {x y z a b : W}
variable {w : Spell W} {p r : Track W}
variable {N b₀ : ℝ}
open Pairing
variable {E : Finset (W × W)} {V S : Finset W}

theorem choice_sum {A B : Type*} (S : Finset A) (F : A → Finset B) :
    ((choices S F).card:ℝ) = ∑ a ∈ S, ((F a).card:ℝ) := by
  rw [card_choices,Nat.cast_sum]

theorem choice_le {A B : Type*} {R : Finset A} {F : A → Finset B} {r : ℝ}
    (h : ∀ a ∈ R, ((F a).card:ℝ) ≤ r) : ((choices R F).card:ℝ) ≤ R.card*r := by
  rw [choice_sum,← nsmul_eq_mul,← sum_const]
  exact sum_le_sum h

theorem choice_ge {A B : Type*} {R : Finset A} {F : A → Finset B} {r : ℝ}
    (h : ∀ a ∈ R, r ≤ ((F a).card:ℝ)) : R.card*r ≤ ((choices R F).card:ℝ) := by
  rw [choice_sum,← nsmul_eq_mul,← sum_const]
  exact sum_le_sum h

def discard (T : Tables s G q) (K : ℕ) (N : ℝ) (i : Bool) (e : W × W) :=
  (words T i e.1 e.2).filter fun w => e ∈ lost T i w K N

def available (T : Tables s G q) (K : ℕ) (N : ℝ) (i : Bool) (e : W × W) :=
  (words T i e.1 e.2).filter fun w => e ∉ lost T i w K N

theorem available_iff {e : W × W} : w ∈ available T K N i e ↔ Usable T K N i e.1 e.2 w :=
  on_filter

theorem stock_limit (hb : Bounds N b₀ T) (i : Bool) :
    ((stock T i).card:ℝ) ≤ (high N)^4 := by
  rw [stock_size,Nat.cast_pow]
  exact pow_le_pow_left₀ (Nat.cast_nonneg _) (hb.index _) _

theorem Room.total_discard (h : Room N K m) (hb : Bounds N b₀ T) (i : Bool)
    (E : Finset (W × W)) : ((choices E (discard T K N i)).card:ℝ) ≤ (high N)^4*dropped N := by
  let R := choices (stock T i) (fun w => lost T i w K N)
  have hc : (choices E (discard T K N i)).card ≤ R.card := by
    apply card_le_card_of_injOn Prod.swap _ Prod.swap_injective.injOn
    rintro ⟨e,w⟩ he
    obtain ⟨hw,hl⟩ := on_filter.mp (mem_choices.mp he).2
    exact mem_choices.mpr ⟨in_stock hw,hl⟩
  apply le_trans (Nat.cast_le.mpr hc)
  apply le_trans (choice_le (fun w _ => h.lost_bound hb i w))
  exact mul_le_mul_of_nonneg_right (stock_limit hb i)
    (rpow_nonneg (zero_lt_one.trans h.one).le _)

end Turaudit.Transport
