module

public import Audit.LoopBound
public import Audit.ZeroLabels

/-! A numerical version of Lemma 11.7's fixed-base pairing argument.
Write r=1/ρ. It gives M² ≤ 49 Δ³ d² r without subsequence extraction. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Low
open Finset Pairing
open scoped Classical

theorem numerical {M P D d r : ℝ} (hD : 1 ≤ D) (hr : 1 ≤ r)
    (h₁ : M^2 ≤ D*(P+3*(M*d))) (h₂ : P ≤ 10*D^2*(2*d^2/(1/r))) :
    M^2 ≤ 49*D^3*d^2*r := by
  rw [one_div,div_inv_eq_mul] at h₂
  have h₃ := mul_le_mul_of_nonneg_left h₂ (zero_le_one.trans hD)
  have h₄ : 0 ≤ (D*r-1)*(D*d)^2 :=
    mul_nonneg (sub_nonneg.mpr (one_le_mul_of_one_le_of_one_le hD hr)) (sq_nonneg _)
  linarith [sq_nonneg (M-3*D*d)]

variable {X I : Type*} [Fintype X] [Fintype I] {A : Option Bool → I}
    {T : Finset (Step X I)} {D g d m : ℕ} {r : ℝ}

theorem asymmetric (h : Thin T g d) (hD : 1 ≤ D) (hr : 1 ≤ r)
    {Z : Finset X} {R : Bool → Finset X}
    (hz : ∀ e ∈ T, e.z ∈ Z) (hx : ∀ e ∈ T, ∀ b, e.r b ∈ R b)
    (hz' : Z.card ≤ D) (hx' : ∀ b, (R b).card ≤ D)
    (hw : Ready m (1/r) ((D:ℝ)^2))
    (hc : ∀ v, ∀ e ∈ pool v A T, separated e)
    (hn : ∀ v, ¬ Darts.Loop table (pool v A T) (2*(m+1))) :
    (T.card:ℝ)^2 ≤ 40*(D:ℝ)^3*((d:ℝ)*g)*r + 9*(D:ℝ)^2*(d:ℝ)^2 := by
  have hp : 0 < r := zero_lt_one.trans_le hr
  rcases T.eq_empty_or_nonempty with ht|⟨e₀,_⟩
  · rw [ht,card_empty,Nat.cast_zero,zero_pow (by decide : 2≠0)]
    positivity
  let v := e₀.z
  have ht : Tickets (pool v A T) ((D:ℝ)^2) (2*((d:ℝ)*g)) := by
    refine ⟨?_,?_,?_⟩
    · intro b
      exact_mod_cast (count_states hx v A b).trans (Nat.pow_le_pow_left (hx' b) _)
    · intro b s u
      exact_mod_cast edge_count (v:=v) (A:=A) h (Subset.refl _) b s u
    · intro b s x
      exact_mod_cast next_count (v:=v) (A:=A) h (Subset.refl _) b s x
  have hl := ht.limit (by positivity) (by positivity) (by positivity) hw (hc v) (hn v)
  rw [pool_count] at hl
  have h₁ : (T.card:ℝ)^2 ≤ D*((live T).card+3*((T.card:ℝ)*d)) := by
    exact_mod_cast (paired_size h Z hz).trans (Nat.mul_le_mul_right _ hz')
  rw [one_div,div_inv_eq_mul] at hl
  have h₂ := mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg (α:=ℝ) D)
  linarith [sq_nonneg ((T.card:ℝ)-3*D*d)]

theorem bound (h : Sparse T d) (hD : 1 ≤ D) (hr : 1 ≤ r)
    {Z : Finset X} {R : Bool → Finset X}
    (hz : ∀ e ∈ T, e.z ∈ Z) (hx : ∀ e ∈ T, ∀ b, e.r b ∈ R b)
    (hz' : Z.card ≤ D) (hx' : ∀ b, (R b).card ≤ D)
    (hw : Ready m (1/r) ((D:ℝ)^2))
    (hc : ∀ v, ∀ e ∈ pool v A T, separated e)
    (hn : ∀ v, ¬ Darts.Loop table (pool v A T) (2*(m+1))) :
    (T.card:ℝ)^2 ≤ 49*(D:ℝ)^3*(d:ℝ)^2*r := by
  have hz'₂ := asymmetric (A:=A) h hD hr hz hx hz' hx' hw hc hn
  apply hz'₂.trans
  have hd : (1:ℝ) ≤ D := by exact_mod_cast hD
  have h₄ : 0 ≤ ((D:ℝ)*r-1)*((D:ℝ)*d)^2 :=
    mul_nonneg (sub_nonneg.mpr (one_le_mul_of_one_le_of_one_le hd hr)) (sq_nonneg _)
  linarith

end Turaudit.Low
