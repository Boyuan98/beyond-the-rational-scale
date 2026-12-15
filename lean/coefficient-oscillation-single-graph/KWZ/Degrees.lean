import KWZ.Scales
import KWZ.Asymptotic

/-! # Ordered edges, the second moment and the capped edge estimate -/
namespace KWZ.Codegree
open SimpleGraph Finset Transition Uniform
open scoped Classical
noncomputable section
variable {X : Type*} [Fintype X] {G : SimpleGraph X} {z : ℝ}

def arcs (G : SimpleGraph X) := ∑ x, deg G x
def squares (G : SimpleGraph X) := ∑ x, deg G x ^ 2

lemma arcs_nonneg (G : SimpleGraph X) : 0 ≤ arcs G := sum_nonneg fun _ _ => deg_nn G _

lemma arcs_deg [DecidableRel G.Adj] :
    arcs G = (Stability.total (Stability.degrees G) : ℝ) := by
  simp only [arcs,deg_nat,Stability.total,Stability.degrees,Nat.cast_sum]

lemma arcs_edges [DecidableRel G.Adj] : arcs G = 2 * (#G.edgeFinset:ℝ) := by
  rw [arcs_deg,Stability.total]
  change ((∑ x, G.degree x : ℕ) : ℝ) = _
  rw [sum_degrees_eq_twice_card_edges]
  norm_num

lemma squares_deg [DecidableRel G.Adj] : squares G = (Stability.mass (Stability.degrees G) : ℝ) := by
  simp only [squares,deg_nat,Stability.mass,Stability.degrees,Nat.cast_sum,Nat.cast_pow]

lemma jensen (G : SimpleGraph X) : arcs G ^2 ≤ (Fintype.card X:ℝ) * squares G := by
  simpa [arcs,squares] using sum_mul_sq_le_sq_mul_sq univ (fun _ : X => (1:ℝ)) (deg G)

lemma arcs_upper {D : ℝ} (h : Cap G D) : arcs G ≤ (Fintype.card X:ℝ) * D := by
  have hs := sum_le_sum (s := univ) fun x _ => h x
  rwa [sum_const,card_univ,nsmul_eq_mul] at hs

lemma arcs_crude (G : SimpleGraph X) : arcs G ≤ (Fintype.card X:ℝ)^2 := by
  rw [sq]
  apply arcs_upper
  intro x
  rw [deg,num_eq,Nat.cast_le]
  exact card_le_univ _

lemma diag_sum (G : SimpleGraph X) :
    ∑ p : X × X, pay (¬Live p) (r G p) = arcs G := by
  rw [Fintype.sum_prod_type]
  apply sum_congr rfl
  intro x _
  simp only [Live,ne_eq,not_not,pay_choose,diagonal]

lemma live_three {p : X × X} (hp : Live p) (hh : ¬big G p) : r G p ≤ 3 := by
  have hn : r G p < 4 := lt_of_not_ge fun h => hh ⟨hp,h⟩
  rw [r_nat] at hn ⊢
  have hn' : Stability.coCount G p < 4 := by exact_mod_cast hn
  exact_mod_cast (show Stability.coCount G p ≤ 3 by omega)

lemma squares_upper (G : SimpleGraph X) :
    squares G ≤ 3*(Fintype.card X:ℝ)^2 + W G + arcs G := by
  have h (p : X × X) : r G p ≤ 3 + pay (big G p) (r G p) + pay (¬Live p) (r G p) := by
    by_cases hp : Live p
    · by_cases hb : big G p
      · simp [hb,hp]
      · simpa only [pay_no hb,not_true_eq_false,hp,pay_false,add_zero] using live_three hp hb
    · rw [pay_yes hp]
      exact le_add_of_nonneg_left (add_nonneg (by norm_num) (pay_nonneg _ (r_nn G p)))
  have hs := sum_le_sum (s := univ) fun p _ => h p
  rw [path_total,sum_add_distrib,sum_add_distrib,sum_const,card_univ,Fintype.card_prod,
    nsmul_eq_mul,Nat.cast_mul,diag_sum] at hs
  unfold squares W
  exact hs.trans_eq (by ring)

lemma Grid.arcs (h : Grid G z) : Codegree.arcs G ≤ z^3001 := by
  apply (arcs_upper h.cap).trans
  rw [h.size,← pow_add]

theorem Grid.squares (h : Grid G z) : Codegree.squares G ≤ 3*z^4000 + 2000000000*z^3999 := by
  have hx := squares_upper G
  rw [h.size,← pow_mul,show 2000*2=4000 by decide] at hx
  linarith only [hx,h.errors.1,h.arcs,h.power (by decide : 3001 ≤ 3999),pow_pos h.pos 3999]

theorem Grid.capped (h : Grid G z) : Codegree.arcs G ≤ 3*z^3000 := by
  have hx := jensen G
  rw [h.size] at hx
  have hu : Codegree.squares G ≤ 5*z^4000 := by
    have ht := mul_lt_mul_of_pos_right h.large (pow_pos h.pos 3999)
    linarith only [ht,h.squares]
  have hp := h.pos
  apply (sq_le_sq₀ (arcs_nonneg G) (by positivity)).mp
  apply hx.trans
  apply (mul_le_mul_of_nonneg_left hu (pow_pos hp _).le).trans
  linarith only [pow_pos hp 6000]

end
end KWZ.Codegree
