module

public import Audit.WordChoose

/-! When a fresh usable word is absent at an off-diagonal pair, the loss at this pair alone is at least half the original supply. -/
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

theorem colour_real (hb : Bounds N b₀ T) (i : Bool) (x y : W) (hs : S.card ≤ K) :
    (((words T i x y).filter (hits S)).card:ℝ) ≤ 4*K*(high N)^2 := by
  apply le_trans (Nat.cast_le.mpr (colour_cost T i x y S))
  push_cast
  have he : 0 ≤ high N := (Nat.cast_nonneg _).trans (hb.index .A)
  rw [sq]
  exact mul_le_mul (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hs) (by norm_num))
    (mul_le_mul (hb.index _) (hb.index _) (Nat.cast_nonneg _) he) (by positivity) (by positivity)

theorem path_min (hh : pathCount N ≤ (s.M 3 0:ℝ)) (i : Bool) (hx : x∈T.V)
    (hy : y∈T.V) (he : x ≠ y) : pathCount N ≤ ((words T i x y).card:ℝ) :=
  hh.trans (Nat.cast_le.mpr (word_count T i hx hy he))

theorem Space.no_fresh (f : Space N K) (hb : Bounds N b₀ T) (hh : pathCount N ≤ (s.M 3 0:ℝ))
    (hx : x∈T.V) (hy : y∈T.V) (he : x≠y) (hs : S.card ≤ K)
    (h : ∀ w, Usable T K N true x y w → hits S w) :
    pathCount N/2 ≤ ((discard T K N true (x,y)).card:ℝ) := by
  let W₀ := words T true x y
  let D := discard T K N true (x,y)
  have hc : W₀ ⊆ D ∪ W₀.filter (hits S) := by
    intro w hw
    by_cases hd : (x,y) ∈ lost T true w K N
    · exact mem_union_left _ (on_filter.mpr ⟨hw,hd⟩)
    · exact mem_union_right _ (on_filter.mpr ⟨hw,h w ⟨hw,hd⟩⟩)
  have hu : (W₀.card:ℝ) ≤ (D.card:ℝ) + ((W₀.filter (hits S)).card:ℝ) := by
    exact_mod_cast (card_le_card hc).trans (card_union_le _ _)
  linarith only [hu,colour_real hb true x y hs,path_min hh true hx hy he,f.colours]

end Turaudit.Transport
