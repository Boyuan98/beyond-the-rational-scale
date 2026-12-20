module

public import Audit.RateCompare

/-! A second moment tail with no spare power gives a slowly raised threshold. The eventual loss estimate must hold for every integer threshold at once. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.PowScale
open Filter Real Topology
open scoped Classical
variable {b : Base} {u v w : ℕ → ℕ} {a c d : ℝ} {j : ℕ}

def threshold (b : Base) (a : ℝ) (i : ℕ) := ⌊b.N i ^ a⌋₊

theorem next_lower (b : Base) (a : ℝ) :
    LowerRate b (fun i => threshold b a i + 1) a := by
  refine ⟨fun ε he => ?_⟩
  filter_upwards [b.one] with i hi
  rw [Nat.cast_add,Nat.cast_one]
  exact (rpow_le_rpow_of_exponent_le hi (sub_le_self _ he.le)).trans
    (Nat.lt_floor_add_one _).le

theorem slow_upper (b : Base) (a : ℝ) {ω : ℕ → ℝ} (h : Tendsto ω atTop (𝓝 0)) :
    UpperRate b (fun i => threshold b (a+ω i) i) a := by
  refine ⟨nat_bound fun ε he => ?_⟩
  filter_upwards [b.one,h.eventually (gt_mem_nhds he)] with i hi hω
  exact (Nat.floor_le (rpow_nonneg (zero_le_one.trans hi) _)).trans
    (rpow_le_rpow_of_exponent_le hi (add_le_add_right hω.le _))

theorem trim {loss : ℕ → ℕ → ℕ}
    (hu : LowerRate b u a) (hv : UpperRate b v (a+2*c))
    (hl : ∀ᶠ i in atTop, ∀ H, loss i H*(H+1)^2 ≤ v i) :
    ∃ K : ℕ → ℕ, UpperRate b K c ∧ ∀ᶠ i in atTop, 2*loss i (K i) < u i := by
  let Q (i : ℕ) (ζ : ℝ) := 2*loss i (threshold b (c+ζ) i)<u i
  have hh (ζ : ℝ) (hz : 0<ζ) (_ : ζ<1/3) : ∀ᶠ i in atTop, Q i ζ := by
    have hk := hu.mul ((next_lower b (c+ζ)).pow 2)
    filter_upwards [hl,((fixedUpper b 2).mul hv).lt hk (by push_cast;linarith)] with i hi hx
    let H := threshold b (c+ζ) i
    have ht := Nat.mul_le_mul_left 2 (hi H)
    rw [← mul_assoc] at ht
    exact lt_of_mul_lt_mul_right' (ht.trans_lt hx)
  obtain ⟨ω,ho,_,hq⟩ := Boundary.slow Q hh
  exact ⟨_,slow_upper b c ho,hq⟩

end Turaudit.PowScale
