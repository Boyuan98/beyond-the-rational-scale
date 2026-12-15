import KWZ.FamilyAccuracy
import KWZ.FamilyLower
import KWZ.NearOrder

/-!
# Necessity for a sequence to attain the upper coefficient
-/
namespace KWZ.Family
open Filter SimpleGraph Finset Uniform Stability Codegree Trim
open scoped Classical
noncomputable section

variable {j : ℕ} (hj : Odd j) (hl : 57 ≤ j)

def rho (j n : ℕ) : ℝ := 4 * coeff (ex j) n ^ 2

lemma rho_identity {n : ℕ} (hn : 0 < n) :
    rho j n * (n:ℝ)^3 = (2*(ex j n : ℝ))^2 := by
  have hp : 0 < (n:ℝ) := by exact_mod_cast hn
  rw [rho,coeff_sq,mul_assoc,div_mul_cancel₀ _ (by positivity)]
  ring

include hj hl in
theorem rho_upper {a : ℝ} (ha : 3 < a) : ∀ᶠ n in atTop, rho j n < a := by
  haveI : NeZero j := ⟨by omega⟩
  let ε := min 1 ((a-3)/4)
  have hp : 0 < ε := lt_min zero_lt_one (by linarith)
  have hc : 3 + 2*ε < a := by linarith only [min_le_right (1:ℝ) ((a-3)/4),ha]
  obtain ⟨N,hN⟩ := eventually_big hj hl hp (min_le_left _ _)
  filter_upwards [eventually_ge_atTop N,eventually_gt_atTop 0] with n hn hn'
  have ht : 0 < (n:ℝ) := by exact_mod_cast hn'
  obtain ⟨G,inst,hg⟩ := exists_isExtremal_free (V := Fin n) (H_ne_bot j)
  have hu := (hN n hn).global_upper (X := Fin n) (by rw [size,Fintype.card_fin,← root_order]) hg.prop
  rw [arcs_edges,card_edgeFinset_of_isExtremal_free hg,size,Fintype.card_fin] at hu
  apply lt_of_le_of_lt _ hc
  apply le_of_mul_le_mul_right _ (show 0 < (n:ℝ)^3 by positivity)
  rw [rho_identity (j := j) hn']
  exact hu

lemma rho_near {L n : ℕ} (hL : stretch ≤ L) (hn : units L ≤ n)
    (hb : Big j (Trim.root n) (tolerance L)) (hl : 3 - tolerance L/2 < rho j n) :
    Close L n (peak (nearest n)) := by
  haveI : NeZero j := ⟨by have hh := hb.long; omega⟩
  have hp : 0 < n := (units_pos hL).trans_le hn
  have ht : 0 < (n:ℝ) := by exact_mod_cast hp
  haveI : NeZero n := ⟨hp.ne'⟩
  obtain ⟨G,inst,hg⟩ := exists_isExtremal_free (V := Fin n) (H_ne_bot j)
  have hu := mul_lt_mul_of_pos_right hl (pow_pos ht 3)
  rw [rho_identity hp] at hu
  have he : 3 * (size (Fin n))^3 ≤ arcs G ^2 + tolerance L/2 * (size (Fin n))^3 := by
    rw [arcs_edges,card_edgeFinset_of_isExtremal_free hg,size,Fintype.card_fin]
    unfold ex at hu
    linarith only [hu]
  obtain ⟨F,_,hf⟩ := hb.extract (by rw [size,Fintype.card_fin,← root_order]) hg.prop he
  have hc := Short.approach_order hL (by rw [Fintype.card_fin];exact hn) hf
  rwa [Fintype.card_fin] at hc

include hj hl in
theorem near_sequence {a : ℕ → ℕ} (ha : Tendsto a atTop atTop)
    (hr : Tendsto (fun i => rho j (a i)) atTop (nhds 3)) :
    Tendsto (fun i => (a i:ℝ)/peak (nearest (a i))) atTop (nhds 1) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨m,hm⟩ := exists_nat_gt (6/ε)
  let L := max stretch m
  have hm' : (m:ℝ) ≤ L := Nat.cast_le.mpr (le_max_right _ _)
  have he : 6 < (L:ℝ)*ε := (div_lt_iff₀ hε).mp (hm.trans_le hm')
  have hL : stretch ≤ L := le_max_left _ _
  obtain ⟨N,hN⟩ := eventually_big hj hl (tolerance_pos L) (tolerance_small L)
  have hx := (tendsto_order.mp hr).1 (3 - tolerance L / 2) (by linarith only [tolerance_pos L])
  filter_upwards [ha.eventually (eventually_ge_atTop N),
    ha.eventually (eventually_ge_atTop (units L)),hx] with i hi hi' hr'
  exact Fixed.close_ratio (peak_pos _) (lt_of_lt_of_le (by decide) hL)
    (rho_near hL hi' (hN _ hi) hr') he

end
end KWZ.Family
