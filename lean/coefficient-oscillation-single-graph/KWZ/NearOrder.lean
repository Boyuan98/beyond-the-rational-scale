import KWZ.Flex

/-!
# Necessity for a sequence to attain the upper coefficient
-/
namespace KWZ.Fixed
open Filter SimpleGraph Finset Uniform Stability Codegree Trim Extract
open scoped Classical
noncomputable section

def rho (n : ℕ) : ℝ := 4 * coeff ex n ^ 2

lemma rho_identity {n : ℕ} (hn : 0 < n) :
    rho n * (n:ℝ)^3 = (2*(ex n : ℝ))^2 := by
  have hp : 0 < (n:ℝ) := by exact_mod_cast hn
  rw [rho,coeff_sq,mul_assoc,div_mul_cancel₀ _ (by positivity)]
  ring

theorem rho_upper {a : ℝ} (ha : 3 < a) : ∀ᶠ n in atTop, rho n < a := by
  let ε := min 1 ((a-3)/4)
  have hp : 0 < ε := lt_min zero_lt_one (by linarith)
  have hc : 3 + 2*ε < a := by linarith only [min_le_right (1:ℝ) ((a-3)/4),ha]
  obtain ⟨N,hN⟩ := eventually_big hp (min_le_left _ _)
  filter_upwards [eventually_ge_atTop N,eventually_gt_atTop 0] with n hn hn'
  have ht : 0 < (n:ℝ) := by exact_mod_cast hn'
  obtain ⟨G,inst,hg⟩ := exists_isExtremal_free (V := Fin n) H_ne_bot
  have hu := (hN n hn).global_upper (X := Fin n) (by rw [size,Fintype.card_fin,← root_order]) hg.prop
  rw [arcs_edges,card_edgeFinset_of_isExtremal_free hg,size,Fintype.card_fin] at hu
  apply lt_of_le_of_lt _ hc
  apply le_of_mul_le_mul_right _ (show 0 < (n:ℝ)^3 by positivity)
  rw [rho_identity hn']
  exact hu

lemma rho_near {L n : ℕ} (hL : stretch ≤ L) (hn : units L ≤ n)
    (hb : Big (Trim.root n) (tolerance L)) (hl : 3 - tolerance L/2 < rho n) :
    Close L n (peak (nearest n)) := by
  have hp : 0 < n := (units_pos hL).trans_le hn
  have ht : 0 < (n:ℝ) := by exact_mod_cast hp
  haveI : NeZero n := ⟨hp.ne'⟩
  obtain ⟨G,inst,hg⟩ := exists_isExtremal_free (V := Fin n) H_ne_bot
  have hu := mul_lt_mul_of_pos_right hl (pow_pos ht 3)
  rw [rho_identity hp] at hu
  have he : 3 * (size (Fin n))^3 ≤ arcs G ^2 + tolerance L/2 * (size (Fin n))^3 := by
    rw [arcs_edges,card_edgeFinset_of_isExtremal_free hg,size,Fintype.card_fin]
    unfold ex at hu
    linarith only [hu]
  obtain ⟨F,_,hf⟩ := hb.extract (by rw [size,Fintype.card_fin,← root_order]) hg.prop he
  have hc := approach_order hL (by rw [Fintype.card_fin];exact hn) hf
  rwa [Fintype.card_fin] at hc

lemma close_ratio {n p L : ℕ} (hp : 0 < p) (hl : 0 < L)
    (h : Close L n p) {ε : ℝ} (he : 6 < (L:ℝ)*ε) :
    dist ((n:ℝ)/p) 1 < ε := by
  have hx : 0 < (p:ℝ) := by exact_mod_cast hp
  have hy : 0 < (L:ℝ) := by exact_mod_cast hl
  have h₁ : (L:ℝ)*n ≤ L*p+6*(p:ℝ) := by exact_mod_cast h.2.1
  have h₂ : (L:ℝ)*p ≤ L*n+6*(p:ℝ) := by exact_mod_cast h.2.2
  have ht := mul_lt_mul_of_pos_right he hx
  rw [Real.dist_eq,abs_lt,lt_sub_iff_add_lt,sub_lt_iff_lt_add,lt_div_iff₀ hx,div_lt_iff₀ hx]
  constructor <;> apply lt_of_mul_lt_mul_left _ hy.le <;> linarith only [ht,h₁,h₂]

theorem near_sequence {a : ℕ → ℕ} (ha : Tendsto a atTop atTop)
    (hr : Tendsto (fun i => rho (a i)) atTop (nhds 3)) :
    Tendsto (fun i => (a i:ℝ)/peak (nearest (a i))) atTop (nhds 1) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨m,hm⟩ := exists_nat_gt (6/ε)
  let L := max stretch m
  have hm' : (m:ℝ) ≤ L := Nat.cast_le.mpr (le_max_right _ _)
  have he : 6 < (L:ℝ)*ε := (div_lt_iff₀ hε).mp (hm.trans_le hm')
  have hL : stretch ≤ L := le_max_left _ _
  obtain ⟨N,hN⟩ := eventually_big (tolerance_pos L) (tolerance_small L)
  have hx := (tendsto_order.mp hr).1 (3 - tolerance L / 2) (by linarith only [tolerance_pos L])
  filter_upwards [ha.eventually (eventually_ge_atTop N),
    ha.eventually (eventually_ge_atTop (units L)),hx] with i hi hi' hr'
  exact close_ratio (peak_pos _) (lt_of_lt_of_le (by decide) hL)
    (rho_near hL hi' (hN _ hi) hr') he

end
end KWZ.Fixed
