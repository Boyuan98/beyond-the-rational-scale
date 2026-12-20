module

public import Audit.MatchFinite

/-! All inequalities for the matching lemma can be made simultaneous in epsilon ≤ theta < 1/300. The order threshold depends on the fixed budget, not on theta, the host, the table or the subset of pairs. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Matching
open Finset Pairing Transport
open scoped Classical
open Real Filter Boards
variable {K : ℕ} {N θ H L R B r t j M : ℝ}

structure Window (N θ : ℝ) (K : ℕ) : Prop where
  one : 1<N
  eps : epsilon ≤ θ
  tiny : θ < 1/300
  cost : 1000*(K+12:ℝ) < N^θ

theorem window (K : ℕ) :
    ∀ᶠ N : ℝ in atTop, ∀ θ : ℝ, epsilon ≤ θ → θ<1/300 → Window N θ K := by
  filter_upwards [eventually_gt_atTop (1:ℝ),
    (tendsto_rpow_atTop (by norm_num [epsilon] : 0<epsilon)).eventually
      (eventually_gt_atTop (1000*(K+12:ℝ)))] with N hn hh
  exact fun _ he ht => ⟨hn,he,ht,hh.trans_le (rpow_le_rpow_of_exponent_le hn.le he)⟩

theorem Window.pos (h : Window N θ K) : 0<N := zero_lt_one.trans h.one

theorem Window.small (h : Window N θ K) : 0<θ :=
  lt_of_lt_of_le (by norm_num [epsilon]) h.eps

theorem Window.gain (h : Window N θ K) {a b C : ℝ} (hc : C≤1000*(K+12:ℝ))
    (ha : a+θ ≤ b) : C*N^a < N^b := by
  apply lt_of_lt_of_le (mul_lt_mul_of_pos_right (hc.trans_lt h.cost) (rpow_pos_of_pos h.pos _))
  rw [← rpow_add h.pos,add_comm]
  exact rpow_le_rpow_of_exponent_le h.one.le ha

def topSize (N θ : ℝ) := N^(1+θ)
def lightSize (N θ : ℝ) := N^(2-16*θ)
def richSize (N θ : ℝ) := N^(2+4*θ)
def riskSize (N θ : ℝ) := N^(1+20*θ)
def sampleSize (N θ : ℝ) := N^(2-18*θ)
def splitSize (N θ : ℝ) := N^(2-37*θ)
def edgeSize (N θ : ℝ) := N^(4-15*θ)
def matchSize (N θ : ℝ) := N^(1-22*θ)
def needSize (N θ : ℝ) := N^(2-θ)
def coverSize (N θ : ℝ) := N^(1+25*θ)

end Turaudit.Matching
