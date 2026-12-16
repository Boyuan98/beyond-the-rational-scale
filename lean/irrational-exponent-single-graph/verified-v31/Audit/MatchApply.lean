module

public import Audit.MatchInputs

/-! The comparison lemma with the literal predicate used by the single-graph construction. Every endpoint lies in the retained set, and comparisons include the diagonal of the matching. -/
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
open Selector

def Compatible {A : Type*} (C : Comp A) (i : Bool) (Y : Finset (A × A)) :=
  ∀ x∈Y, ∀ y∈Y, C i x.1 x.2 y.1 y.2

def Supply {A : Type*} (C : Comp A) (i : Bool) (N θ : ℝ) :=
  ∀ E : Finset (A × A), off E → needSize N θ ≤ (E.card:ℝ) →
    ∃ Y ⊆ E, matchSize N θ ≤ (Y.card:ℝ) ∧ Independent Y ∧ Compatible C i Y

theorem Window.supply (h : Window N θ K) (hr : Room N K m) (hb : Bounds N b₀ T)
    (hh : pathCount N ≤ (s.M 3 0:ℝ)) (hv : V ⊆ T.V) (i : Bool) :
    Supply (Wire.comparable (alphabet T K N V) K) i N θ := by
  intro E ho he
  have hp : 0 ≤ budget N θ/2 := div_nonneg (rpow_nonneg h.pos.le _) (by norm_num)
  have ht := h.comparison.trans_le (pow_le_pow_left₀ hp (h.usages hr hb hh hv ho he i) 2)
  obtain ⟨Y,hy,hs,hd,hq⟩ := (h.control hb hv E i).extract h.scale (h.value hb hv)
    (matched T K N E i) ht
  exact ⟨Y,hy,hs,hd,fun x hx y hy => (hq x hx y hy).compare (realizes T K N V i)⟩

end Turaudit.Matching
