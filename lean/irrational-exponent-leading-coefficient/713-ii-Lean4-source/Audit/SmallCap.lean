module

public import Audit.SmallWalk

/-! One subpower factor handles every choice of base lines, every token set, and every charge in the small-codegree argument. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Small
open Finset SimpleGraph Pairing Filter PowScale Real Topology
open scoped Classical
variable {W E : Type*} {S T : Finset E} {p : E → Twin W} {q Q n m : ℕ}
    {A : Option Bool → W} {v : W} {b : Bool} {s : W × W} {ρ : ℝ}
variable [Fintype W] {L : Finset (Single W)}

def Cap (W : Type*) [Fintype W] (m g : ℕ) :=
  ∃ ρ : ℝ, 0<ρ ∧ 10 ≤ g*ρ ∧ Ready m ρ ((Fintype.card W:ℝ)^2)

theorem Cap.bound {g : ℕ} (hg : Cap W m g) (h : Shut L m) (hl : Legal L S p)
    (ht : Tests S p q) : S.card ≤ g*q := by
  obtain ⟨ρ,hr,hg,hw⟩ := hg
  have he := (obstruction h hl ht hr hw).trans (mul_le_mul_of_nonneg_right hg (Nat.cast_nonneg _))
  have hh := (mul_le_mul_iff_right₀ hr).mp
    (he.trans_eq (show (g:ℝ)*ρ*(q:ℝ)=ρ*(g*q) by ring))
  exact_mod_cast hh

theorem caps {X : ℕ → Type*} [∀ i, Fintype (X i)] {b : Base} {m : ℕ → ℕ}
    (hl : Darts.Length b m) (hx : UpperRate b (fun i => Fintype.card (X i)) 2) :
    ∃ g : ℕ → ℕ, UpperRate b g 0 ∧ ∀ᶠ i in atTop, Cap (X i) (m i) (g i) := by
  let P (i : ℕ) (ε : ℝ) := Cap (X i) (m i) (threshold b (0+ε) i)
  have hh (ε : ℝ) (he : 0<ε) (_ : ε<1/3) : ∀ᶠ i in atTop, P i ε := by
    have hr := Darts.long_enough hl (half_pos he) (by norm_num : (0:ℝ) ≤ 3) 5
    filter_upwards [hr,b.one,b.dominates (half_pos he) 11,hx.est.sq.strict (c:=5) (by norm_num)]
      with i hi ho hd hs
    have hp : 0<b.N i := zero_lt_one.trans_le ho
    refine ⟨b.N i ^ (-(ε/2)),rpow_pos_of_pos hp _,?_,?_⟩
    · rw [rpow_neg hp.le,← div_eq_mul_inv,le_div_iff₀ (rpow_pos_of_pos hp _)]
      have h₁ : 1 ≤ b.N i ^ (ε/2) := by linarith
      have h₂ := mul_le_mul_of_nonneg_right hd.le (zero_le_one.trans h₁)
      rw [← rpow_add hp,show ε/2+ε/2=0+ε by ring] at h₂
      unfold threshold
      linarith only [h₁,h₂,Nat.lt_floor_add_one (b.N i^(0+ε))]
    · exact fun t ht => hi t (ht.trans (mul_le_mul_of_nonneg_left hs (by norm_num)))
  obtain ⟨ω,ho,_,ht⟩ := Boundary.slow P hh
  exact ⟨_,slow_upper b 0 ho,ht⟩

end Turaudit.Small
