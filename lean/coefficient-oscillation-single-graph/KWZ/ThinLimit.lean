import KWZ.Thin
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Excluding *only* sequences tending to the peak
This version quantifies over all free graphs. No upper envelope is required.
-/
namespace KWZ.Thin
open SimpleGraph Finset Filter
noncomputable section
variable {V : Type*} {H : SimpleGraph V}

def normalized (n m : ℕ) := (m:ℝ) / size32 n

def PeakGraphs (H : SimpleGraph V) : Prop :=
  ∃ u a : ℕ → ℕ, StrictMono u ∧ (∀ i, Realized H (trough (u i)) (a i)) ∧
    Tendsto (fun i => normalized (trough (u i)) (a i)) atTop (nhds (Real.sqrt 3/2))

lemma sq_formula (n m : ℕ) :
    4 * normalized n m ^ 2 = 4*(m:ℝ)^2/(n:ℝ)^3 := by
  rw [normalized,div_pow,size32_sq,mul_div_assoc]

lemma norm_of_square {n a : ℕ → ℕ}
    (h : Tendsto (fun i => 4 * normalized (n i) (a i)^2) atTop (nhds 3)) :
    Tendsto (fun i => normalized (n i) (a i)) atTop (nhds (Real.sqrt 3/2)) := by
  have ht := h.sqrt.div_const 2
  have hc (r m : ℕ) : Real.sqrt (4*normalized r m^2) / 2 = normalized r m := by
    have hp : 0 ≤ normalized r m := div_nonneg (Nat.cast_nonneg _) (size32_nonneg _)
    rw [show 4 * normalized r m ^ 2 = (2*normalized r m)^2 by ring,
      Real.sqrt_sq (by positivity)]
    ring
  simpa only [hc] using ht

lemma bar {i n m : ℕ} (hn : 0 < n) (h : Window (i+1) n m) :
    3 - 1 / ((i:ℝ)+1) ≤ 4 * normalized n m ^ 2 ∧ 4 * normalized n m ^ 2 ≤ 3 := by
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  rw [sq_formula]
  constructor
  · have hl : 3*((i:ℝ)+1)*(n:ℝ)^3 < 4*((i:ℝ)+1)*(m:ℝ)^2 + (n:ℝ)^3 := by
      exact_mod_cast h.1
    field_simp
    linarith only [hl]
  · rw [div_le_iff₀ (by positivity)]
    exact_mod_cast h.2

lemma bar_limit {f : ℕ → ℝ}
    (hl : ∀ i : ℕ, 3 - 1 / ((i:ℝ)+1) ≤ f i)
    (hu : ∀ b : ℝ, 3 < b → ∀ᶠ i in atTop, f i < b) :
    Tendsto f atTop (nhds 3) := by
  have ht : Tendsto (fun i : ℕ => 3 - 1 / ((i:ℝ)+1)) atTop (nhds 3) := by
    simpa using tendsto_one_div_add_atTop_nhds_zero_nat.const_sub 3
  refine tendsto_order.2 ⟨fun b hb => ?_,hu⟩
  filter_upwards [ht.eventually (lt_mem_nhds hb)] with i hi
  exact lt_of_lt_of_le hi (hl i)

theorem window_implies_peak : WindowSequence H → PeakGraphs H := by
  rintro ⟨u,a,hu,ha⟩
  have hw := fun i => bar (trough_pos _) (ha i).2
  refine ⟨u,a,hu,fun i => (ha i).1,norm_of_square ?_⟩
  exact bar_limit (fun i => (hw i).1) (fun _ hh =>
    Eventually.of_forall fun i => (hw i).2.trans_lt hh)

theorem gap_iff_no_peak (h : H ≠ ⊥) :
    Gap (fun n => extremalNumber n H) ↔ ¬ PeakGraphs H := by
  constructor
  · rintro ⟨d,hd,K,hK⟩ ⟨u,a,hu,ha,ht⟩
    have hh := ((ht.pow 2).const_mul (4*(d:ℝ))).add_const 1
    have hp : 4*(d:ℝ)*(Real.sqrt 3/2)^2 + 1 ≤ 3*(d:ℝ) := by
      apply le_of_tendsto hh
      filter_upwards [eventually_ge_atTop K] with i hi
      have he := (realized_iff h _ _).mp (ha i)
      let n := trough (u i)
      have hn : 0 < (n:ℝ) := by exact_mod_cast trough_pos (u i)
      have hl : 4*d*(a i)^2 + n^3 ≤ 3*d*n^3 :=
        (Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left he 2)) _).trans
          (hK _ (hi.trans (hu.id_le i)))
      change 4*(d:ℝ)*normalized n (a i)^2 + 1 ≤ 3*(d:ℝ)
      rw [normalized,div_pow,size32_sq,← mul_div_assoc,div_add_one (by positivity),
        div_le_iff₀ (by positivity)]
      exact_mod_cast hl
    rw [div_pow,Real.sq_sqrt (by norm_num)] at hp
    linarith only [hp]
  · exact fun h' => (gap_iff_no_window h).mpr (mt window_implies_peak h')

/-- For the extremal sequence itself it suffices to know the upper
envelope on even powers. -/
theorem gap_iff_no_extremal_peak (h : H ≠ ⊥)
    (hub : ∀ b : ℝ, 3 < b → ∀ᶠ k in atTop,
      4 * normalized (trough k) (extremalNumber (trough k) H)^2 < b) :
    Gap (fun n => extremalNumber n H) ↔
    ¬ ∃ u : ℕ → ℕ, StrictMono u ∧ Tendsto
      (fun i => normalized (trough (u i)) (extremalNumber (trough (u i)) H))
        atTop (nhds (Real.sqrt 3/2)) := by
  constructor
  · rintro hg ⟨u,hu,ht⟩
    exact (gap_iff_no_peak h).mp hg ⟨u,_,hu,fun i => (realized_iff h _ _).mpr le_rfl,ht⟩
  · intro hs
    apply (gap_iff_no_window h).mpr
    rintro ⟨u,a,hu,ha⟩
    refine hs ⟨u,hu,norm_of_square (bar_limit ?_ (fun b hb => hu.tendsto_atTop.eventually (hub b hb)))⟩
    intro i
    refine (bar (trough_pos _) (ha i).2).1.trans ?_
    rw [sq_formula,sq_formula]
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _)
        (Nat.cast_le.mpr ((realized_iff h _ _).mp (ha i).1)) 2) (by norm_num)) (by positivity)

end
end KWZ.Thin
