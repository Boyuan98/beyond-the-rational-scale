module

public import Audit.RouteTranslations

/-! A common range for the powers in §§9.1–2. It pays for integer rounding, the diagonal and the missing pairs. No threshold depends on the indices selected later. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Routing
open Selector Finset Transport Matching Boards Real Filter
open scoped Classical
variable {N v a b c d : ℝ} {V : Type*} [Fintype V] {C : Comp V}

structure Large (N : ℝ) : Prop where
  one : 1<N
  cost : 1000000 < N^epsilon

theorem large : ∀ᶠ N : ℝ in atTop, Large N := by
  filter_upwards [eventually_gt_atTop (1:ℝ),
    (tendsto_rpow_atTop (by norm_num [epsilon] : 0<epsilon)).eventually
      (eventually_gt_atTop (1000000:ℝ))] with N h₁ h₂
  exact ⟨h₁,h₂⟩

theorem Large.pos (h : Large N) : 0<N := zero_lt_one.trans h.one

theorem Large.gain (h : Large N) (hc : c≤1000000) (he : a+epsilon ≤ b) :
    c*N^a < N^b := by
  apply lt_of_lt_of_le (mul_lt_mul_of_pos_right (hc.trans_lt h.cost) (rpow_pos_of_pos h.pos _))
  rw [← rpow_add h.pos,add_comm]
  exact rpow_le_rpow_of_exponent_le h.one.le he

theorem Large.constant (h : Large N) (hc : c≤1000000) (he : epsilon ≤ b) : c < N^b :=
  hc.trans_lt (h.cost.trans_le (rpow_le_rpow_of_exponent_le h.one.le he))

def ratioCut := 3*epsilon
def diffCut := 80*epsilon
def fullCut := 10000*epsilon
def ratioSize (N : ℝ) := N^(1-70*epsilon)
def reserve (N : ℝ) := N^(1-2*epsilon)
def coveredSize (N : ℝ) := N^(2-73*epsilon)
def baseSize (N : ℝ) := N^(1-4200*epsilon)
def finalSize (N : ℝ) := N^(1-5000*epsilon)
def labelSize (N : ℝ) := N^(1+1100000*epsilon)

theorem Large.initial (h : Large N) (hv : low N/2 ≤ (Fintype.card V:ℝ)) :
    needSize N ratioCut ≤ ((univ : Finset V).offDiag.card:ℝ) := by
  have he : 4 < low N := h.constant (by norm_num) (by norm_num [epsilon])
  have hg : 8*needSize N ratioCut < (low N)^2 := by
    unfold needSize low
    rw [← rpow_mul_natCast h.pos.le]
    exact h.gain (by norm_num) (by norm_num [ratioCut,epsilon])
  have hh := Count.offdiag_identity (univ : Finset V)
  rw [card_univ] at hh
  have hc := congrArg (Nat.cast (R:=ℝ)) hh
  push_cast at hc
  have hl := pow_le_pow_left₀ (show 0 ≤ low N/2 by linarith) hv 2
  have hx : 2 ≤ (Fintype.card V:ℝ) := by linarith
  nlinarith only [hc,hl,hg,hx]

end Turaudit.Routing
