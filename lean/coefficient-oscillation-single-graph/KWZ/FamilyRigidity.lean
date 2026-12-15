import KWZ.FamilyPeak
import KWZ.FamilyGap

/-! # Quantified versions for all even lengths with an absolute error parameter -/
namespace KWZ.Family
open Filter SimpleGraph Finset Stability
open KWZ.Fixed (high high_pos high_eq high_small close_ratio gapDenom gap_real explicitGap)
noncomputable section

variable {j : ℕ} (hj : Odd j) (hlong : 57 ≤ j)

variable {X : Type} [Fintype X] {G : SimpleGraph X} [DecidableRel G.Adj]

lemma edge_ratio (hg : (H j).Free G) : (#G.edgeFinset:ℝ) / size32 (Fintype.card X) ≤
    coeff (ex j) (Fintype.card X) :=
  div_le_div_of_nonneg_right (Nat.cast_le.mpr (card_edgeFinset_le_extremalNumber hg))
    (size32_nonneg _)

include hj hlong in
/-- The upper bound for arbitrary host graphs, fixed forbidden graph. -/
theorem upper_graph {ε : ℝ} (hp : 0 < ε) :
    ∃ N : ℕ, ∀ {X : Type} [Fintype X] (G : SimpleGraph X) [DecidableRel G.Adj],
      N ≤ Fintype.card X → (H j).Free G →
      (#G.edgeFinset:ℝ) / size32 (Fintype.card X) < Real.sqrt 3/2 + ε := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp (coeff_above hj hlong (show high < high+ε by linarith))
  exact ⟨N,fun G _ hn hg => (edge_ratio hg).trans_lt (hN _ hn)⟩

lemma rho_large {L n : ℕ} (hc : high - tolerance L/32 ≤ coeff (ex j) n) :
    3 - tolerance L/2 < rho j n := by
  have hp := tolerance_pos L
  have hx : high^2 ≤ (coeff (ex j) n + tolerance L/32)^2 :=
    pow_le_pow_left₀ high_pos.le (by linarith only [hc]) 2
  by_cases hu : high ≤ coeff (ex j) n
  · have h := pow_le_pow_left₀ high_pos.le hu 2
    unfold rho
    linarith only [h,high_eq,hp]
  · have he := mul_le_mul_of_nonneg_left ((le_of_not_ge hu).trans high_small) hp.le
    have ht := mul_le_mul_of_nonneg_left (tolerance_small L) hp.le
    unfold rho
    linarith only [hx,high_eq,he,ht,hp]

/-- The rigidity estimate with both quantifiers over the error kept explicit. -/
theorem rigidity {η : ℝ} (hη : 0 < η) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ j : ℕ, Odd j → 57 ≤ j → ∃ N : ℕ, ∀ {X : Type} [Fintype X] (G : SimpleGraph X)
      [DecidableRel G.Adj], N ≤ Fintype.card X → (H j).Free G →
      Real.sqrt 3/2 - δ ≤ (#G.edgeFinset:ℝ) / size32 (Fintype.card X) →
      ∃ i : ℕ, 0 < i ∧ |(Fintype.card X:ℝ) / (3:ℝ)^(2*i-1) - 1| < η := by
  obtain ⟨m,hm⟩ := exists_nat_gt (6/η)
  let L := max stretch m
  have hm' : (m:ℝ) ≤ L := Nat.cast_le.mpr (le_max_right _ _)
  have ht : 6 < (L:ℝ)*η := (div_lt_iff₀ hη).mp (hm.trans_le hm')
  have hL : stretch ≤ L := le_max_left _ _
  refine ⟨tolerance L / 32,div_pos (tolerance_pos _) (by norm_num),?_⟩
  intro j hj' hjlong
  obtain ⟨N,hN⟩ := eventually_big hj' hjlong (tolerance_pos L) (tolerance_small L)
  refine ⟨max N (units L),?_⟩
  intro X _ G _ hn hg hc
  obtain ⟨h₁,h₂⟩ := max_le_iff.mp hn
  let k := nearest (Fintype.card X)
  have hq := rho_near hL h₂ (hN _ h₁) (rho_large (hc.trans (edge_ratio hg)))
  have he := close_ratio (peak_pos k) (lt_of_lt_of_le (by decide) hL) hq ht
  rw [Real.dist_eq,peak_power,Nat.cast_pow,Nat.cast_ofNat] at he
  exact ⟨k+1,Nat.succ_pos _,by rw [show 2*(k+1)-1=2*k+1 by omega]; exact he⟩

include hj hlong in
theorem even_limit_bound :
    ∀ᶠ k in atTop, coeff (ex j) (trough k) ≤ Real.sqrt 3/2 - explicitGap := by
  obtain ⟨K,hK⟩ := gap_numeric hj hlong
  filter_upwards [eventually_ge_atTop K] with k hk
  have hp : 0 < (trough k:ℝ) := by exact_mod_cast trough_pos k
  apply gap_real _ (coeff_nn (m := j) _)
  rw [coeff_sq,← mul_div_assoc,div_add_one (by positivity),div_le_iff₀ (by positivity)]
  exact_mod_cast hK _ hk

include hj hlong in
theorem lower_limit_bound : liminf (coeff (ex j)) atTop ≤ Real.sqrt 3/2 - explicitGap := by
  rw [liminf_eq]
  apply csSup_le
  · exact ⟨0,Eventually.of_forall coeff_nn⟩
  · intro b hb
    obtain ⟨k,hk,hu⟩ := ((trough_strict.tendsto_atTop.eventually hb).and (even_limit_bound hj hlong)).exists
    exact hk.trans hu

end
end KWZ.Family
