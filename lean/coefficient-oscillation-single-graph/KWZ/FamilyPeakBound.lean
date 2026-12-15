import KWZ.FamilyNear
import Mathlib.Combinatorics.SimpleGraph.Extremal.TuranDensity

/-!
# Sufficiency near a field order
We apply antitonicity of edge density to move left from a field order.
Monotonicity of the number of edges moves right.
-/
namespace KWZ.Family
open Filter SimpleGraph
noncomputable section

variable {m : ℕ} (hm : Odd m) (hlong : 57 ≤ m)

include hm in
lemma peak_sq (k : ℕ) :
    3*(peak k:ℝ)*((peak k:ℝ)-1)^2 ≤ 4*(ex m (peak k):ℝ)^2 := by
  have h : 3*(peak k:ℝ)*((↑(peak k-1):ℝ))^2 ≤ 4*(ex m (peak k):ℝ)^2 := by
    exact_mod_cast peak_bound hm k
  rwa [Nat.cast_sub (show 1 ≤ peak k from peak_pos k),Nat.cast_one] at h

lemma density_le {n p : ℕ} (hn : 2 ≤ n) (hp : n ≤ p) :
    (ex m p:ℝ)*n*((n:ℝ)-1) ≤ (ex m n:ℝ)*p*((p:ℝ)-1) := by
  have hh := antitoneOn_extremalNumber_div_choose_two (H m) (show n ∈ Set.Ici 2 from hn)
    (show p ∈ Set.Ici 2 from hn.trans hp) hp
  have h₁ : 0 < (n.choose 2:ℝ) := by exact_mod_cast Nat.choose_pos hn
  have h₂ : 0 < (p.choose 2:ℝ) := by exact_mod_cast Nat.choose_pos (hn.trans hp)
  rw [div_le_div_iff₀ h₂ h₁,Nat.cast_choose_two,Nat.cast_choose_two] at hh
  unfold ex
  linarith only [hh]

include hm in
lemma left_sq {n k : ℕ} (hn : 2 ≤ n) (hp : n ≤ peak k) :
    3 * (n:ℝ)^2 * ((n:ℝ)-1)^2 ≤ 4 * (peak k:ℝ) * (ex m n:ℝ)^2 := by
  have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hp' : (n:ℝ) ≤ peak k := by exact_mod_cast hp
  have he := density_le (m := m) hn hp
  have hs := pow_le_pow_left₀ (by
    have h : 0 ≤ (n:ℝ)-1 := by linarith
    positivity) he 2
  have ht := mul_le_mul_of_nonneg_right (peak_sq hm k)
    (show 0 ≤ (n:ℝ)^2 * ((n:ℝ)-1)^2 by positivity)
  apply le_of_mul_le_mul_right _ (show 0 < (peak k:ℝ)*((peak k:ℝ)-1)^2 by
    have hp₀ : 0 < (peak k:ℝ) := by linarith
    have h : 0 < (peak k:ℝ)-1 := by linarith
    positivity)
  linarith only [ht,hs]

include hm in
lemma rho_left {n k : ℕ} (hn : 2 ≤ n) (hp : n ≤ peak k) :
    3 * ((n:ℝ)/peak k) * (1-(n:ℝ)⁻¹)^2 ≤ rho m n := by
  have hn' : 0 < n := by omega
  have ht : 0 < (n:ℝ) := by exact_mod_cast hn'
  have hq : 0 < (peak k:ℝ) := by exact_mod_cast peak_pos k
  apply le_of_mul_le_mul_right _ (show 0 < (n:ℝ)^3 by positivity)
  rw [rho_identity (j := m) hn']
  apply le_of_mul_le_mul_right _ hq
  have hh : 3 * ((n:ℝ)/peak k) * (1-(n:ℝ)⁻¹)^2 * (n:ℝ)^3 * peak k =
      3 * (n:ℝ)^2 * ((n:ℝ)-1)^2 := by field_simp
  rw [hh]
  linarith only [left_sq hm hn hp]

include hm in
lemma rho_right {n k : ℕ} (hp : peak k ≤ n) :
    3 * ((peak k:ℝ)/n) * ((peak k:ℝ)/n-(n:ℝ)⁻¹)^2 ≤ rho m n := by
  have hn := lt_of_lt_of_le (peak_pos k) hp
  have ht : 0 < (n:ℝ) := by exact_mod_cast hn
  apply le_of_mul_le_mul_right _ (show 0 < (n:ℝ)^3 by positivity)
  rw [rho_identity (j := m) hn]
  have hh : 3 * ((peak k:ℝ)/n) * ((peak k:ℝ)/n-(n:ℝ)⁻¹)^2 * (n:ℝ)^3 =
      3*(peak k:ℝ)*((peak k:ℝ)-1)^2 := by field_simp
  rw [hh]
  apply (peak_sq hm k).trans
  have hu : (ex m (peak k):ℝ)^2 ≤ (ex m n:ℝ)^2 := by exact_mod_cast Nat.pow_le_pow_left (ex_mono m hp) 2
  linarith only [hu]

include hm hlong in
theorem rho_peak {a j : ℕ → ℕ} (ha : Tendsto a atTop atTop)
    (h : Tendsto (fun i => (a i:ℝ)/peak (j i)) atTop (nhds 1)) :
    Tendsto (fun i => rho m (a i)) atTop (nhds 3) := by
  have hi : Tendsto (fun i => (a i:ℝ)⁻¹) atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp ha)
  have hr : Tendsto (fun i => (peak (j i):ℝ)/a i) atTop (nhds 1) := by
    simpa only [inv_div,inv_one] using h.inv₀ one_ne_zero
  have hl : Tendsto (fun i => 3 * ((a i:ℝ)/peak (j i)) * (1-(a i:ℝ)⁻¹)^2) atTop (nhds 3) := by
    simpa only [sub_zero,one_pow,mul_one] using (h.const_mul 3).mul ((hi.const_sub 1).pow 2)
  have hu : Tendsto (fun i => 3 * ((peak (j i):ℝ)/a i) *
      ((peak (j i):ℝ)/a i - (a i:ℝ)⁻¹)^2) atTop (nhds 3) := by
    simpa only [sub_zero,one_pow,mul_one] using (hr.const_mul 3).mul ((hr.sub hi).pow 2)
  rw [tendsto_order]
  refine ⟨fun b hb => ?_,fun b hb => ha.eventually (rho_upper hm hlong hb)⟩
  filter_upwards [ha.eventually (eventually_ge_atTop 2),(tendsto_order.mp hl).1 _ hb,
    (tendsto_order.mp hu).1 _ hb] with i hn h₁ h₂
  rcases le_total (a i) (peak (j i)) with hp|hp
  · exact h₁.trans_le (rho_left hm hn hp)
  · exact h₂.trans_le (rho_right hm hp)

end
end KWZ.Family
