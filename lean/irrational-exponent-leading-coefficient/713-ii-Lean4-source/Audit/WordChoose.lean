module

public import Audit.WordCut

/-! Uniform numerical room for a fresh terminal position and four fresh colours. No order threshold depends on a particular start or table. -/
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

structure Space (N : ℝ) (K : ℕ) : Prop where
  remove : 2*fewStarts N ≤ low N
  ends : 2*(K+1:ℝ) ≤ low N
  colours : 8*K*(high N)^2 ≤ pathCount N
  gain : startLoss N < (low N/2)*(pathCount N/2)

theorem space (K : ℕ) : ∀ᶠ N : ℝ in atTop, Space N K := by
  filter_upwards [eventually_gt_atTop (0:ℝ),
    eventually_scaled (show (4:ℝ)/5 < 1-epsilon by norm_num [epsilon]) 2,
    (tendsto_rpow_atTop (by norm_num [epsilon] : 0<1-epsilon)).eventually
      (eventually_ge_atTop (2*(K+1:ℝ))),
    eventually_scaled (show (1+epsilon)*2 < 3-epsilon by norm_num [epsilon]) (8*K),
    eventually_scaled (show (7:ℝ)/2 < 1-epsilon+(3-epsilon) by norm_num [epsilon]) 8]
    with N hp h₁ h₂ h₃ h₄
  rw [rpow_mul hp.le,rpow_two] at h₃
  refine ⟨h₁,h₂,h₃,?_⟩
  rw [rpow_add hp] at h₄
  unfold startLoss low pathCount
  linarith only [h₄,rpow_pos_of_pos hp ((7:ℝ)/2)]

theorem Space.left (f : Space N K) (h : Room N K m) (hb : Bounds N b₀ T) :
    low N/2 ≤ ((starts T K N).card:ℝ) := by
  have hs : ((T.V.card:ℝ)) ≤ ((T.V \ starts T K N).card:ℝ) + (starts T K N).card := by
    exact_mod_cast Nat.sub_le_iff_le_add.mp (le_card_sdiff (starts T K N) T.V)
  linarith only [hs,h.removed hb,f.remove,show low N ≤ (T.V.card:ℝ) from hb.common]

theorem Space.ends_left (f : Space N K) (hb : Bounds N b₀ T) (hs : S.card ≤ K) (x : W) :
    low N/2 ≤ ((T.V \ insert x S).card:ℝ) := by
  have he : (T.V.card:ℝ) ≤ ((T.V \ insert x S).card:ℝ) + ((insert x S).card:ℝ) := by
    exact_mod_cast Nat.sub_le_iff_le_add.mp (le_card_sdiff (insert x S) T.V)
  have hi : ((insert x S).card:ℝ) ≤ (K:ℝ)+1 := by
    exact_mod_cast (card_insert_le x S).trans (Nat.add_le_add_right hs 1)
  linarith only [he,hi,f.ends,show low N ≤ (T.V.card:ℝ) from hb.common]

end Turaudit.Transport
