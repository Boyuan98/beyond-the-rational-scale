module

public import Audit.MatchScale

/-! A single numerical certificate for the full second moment, before separating light and large terms. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Matching
open Finset Pairing Transport
open scoped Classical
open Real Filter Boards
variable {K : ℕ} {N θ H L R B r t j M : ℝ}

def budget (N θ : ℝ) := N^(5-2*θ)

theorem Window.remove (h : Window N θ K) :
    2*(high N)^4 * dropped N ≤ budget N θ := by
  have hh := h.tiny
  have he := h.eps
  unfold high dropped budget
  rw [mul_assoc,← rpow_mul_natCast h.pos.le,← rpow_add h.pos]
  exact (h.gain (by linarith [Nat.cast_nonneg (α:=ℝ) K]) (by push_cast;linarith)).le

theorem Window.amount (h : Window N θ K) : budget N θ ≤ needSize N θ*pathCount N := by
  unfold budget needSize pathCount
  rw [← rpow_add h.pos]
  exact rpow_le_rpow_of_exponent_le h.one.le (by linarith [h.eps])

theorem Window.comparison (h : Window N θ K) :
    (topSize N θ)^4*((topSize N θ)^4*lightSize N θ + edgeSize N θ*richSize N θ +
      (topSize N θ)^5*matchSize N θ) < (budget N θ/2)^2 := by
  have hk := Nat.cast_nonneg (α:=ℝ) K
  have he := h.small
  have hn := h.pos
  have h₁ : 12*((topSize N θ)^4*((topSize N θ)^4*lightSize N θ)) < (budget N θ)^2 := by
    unfold topSize lightSize budget
    simp only [← rpow_mul_natCast hn.le,← rpow_add hn]
    exact h.gain (by linarith) (by push_cast;linarith)
  have h₂ : 12*((topSize N θ)^4*(edgeSize N θ*richSize N θ)) < (budget N θ)^2 := by
    unfold topSize edgeSize richSize budget
    simp only [← rpow_mul_natCast hn.le,← rpow_add hn]
    exact h.gain (by linarith) (by push_cast;linarith)
  have h₃ : 12*((topSize N θ)^4*((topSize N θ)^5*matchSize N θ)) < (budget N θ)^2 := by
    unfold topSize matchSize budget
    simp only [← rpow_mul_natCast hn.le,← rpow_add hn]
    exact h.gain (by linarith) (by push_cast;linarith)
  linarith only [h₁,h₂,h₃]

end Turaudit.Matching
