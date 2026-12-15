import KWZ.PairLocal

/-! # A finite square form of the transition lemma (Lemma 3.4) -/
namespace KWZ.Transition
open SimpleGraph Finset KWZ.Walk
open scoped Classical
noncomputable section
variable {X : Type*} [Fintype X] {G : SimpleGraph X} {w : Weight X} {T U : ℝ}

lemma sufficient_weight {n M W J T U : ℝ}
    (hu : 1 ≤ U) (ht : 1 ≤ T) (hn : 57600*U < n)
    (hm : 0 ≤ M) (he : M^2 ≤ n*W) (hj : W ≤ J+M*(120*U)) (hp : n^3*U*T ≤ M^2) :
    2*((W+n^2*(U*T))/8) < J := by
  have hU : 0 < U := by linarith
  have hN : 0 < n := by linarith
  have h₁ : n^2*(U*T) ≤ W := by
    apply le_of_mul_le_mul_left _ hN
    linarith only [he,hp]
  have h₂ : 240*n*U < M := by
    have hx := mul_lt_mul_of_pos_right hn (show 0 < n^2*U by positivity)
    have hy := mul_le_mul_of_nonneg_left ht (show 0 ≤ n^3*U by positivity)
    apply lt_of_pow_lt_pow_left₀ 2 hm
    linarith only [hx,hy,hp]
  have hM : 0 < M := lt_trans (by positivity) h₂
  have h₃ : 240*M*U < W := by
    apply lt_of_mul_lt_mul_left _ hN.le
    linarith only [he,mul_lt_mul_of_pos_right h₂ hM]
  linarith only [h₁,h₃,hj]

lemma Limits.total_goal (h : Limits G w T U) (ht : 1 ≤ T) (hn : 57600*U < Fintype.card X)
    (hp : (Fintype.card X:ℝ)^3*U*T ≤ (total w)^2) :
    2 * ∑ a, threshold w T U a < ∑ a, row (paired w) a := by
  have hs := sufficient_weight h.hu ht hn h.total_nonneg (raw_square w) h.retained hp
  unfold threshold
  rw [← sum_divide,sum_add_distrib,sum_const,card_univ,Fintype.card_prod,nsmul_eq_mul,
    Nat.cast_mul,← sq]
  exact hs

theorem transition_bound (hg : Fixed.H.Free G) (h : Limits G w T U)
    {b : ℝ} (hb : 0 < b) (hd : (Fintype.card X : ℝ)^2 ≤ b^58)
    (hc : 1000000000*b^2 < T) (ht : 1 ≤ T) (hn : 57600*U < Fintype.card X) :
    (total w)^2 < (Fintype.card X:ℝ)^3*U*T := by
  by_contra! hp
  have hpos (a : X × X) : 0 < threshold w T U a := by
    have hU : 0 < U := by linarith only [h.hu]
    exact div_pos (add_pos_of_nonneg_of_pos (h.raw_nn a) (mul_pos hU h.ht)) (by norm_num)
  have hd' : (Fintype.card (X × X):ℝ) ≤ b^58 := by
    rw [Fintype.card_prod,Nat.cast_mul,← sq]
    exact hd
  have hx : (↑(58:ℕ):ℝ)^2 * (4*6*(4096/T)*b^2) < 1 := by
    rw [← mul_div_assoc,div_mul_eq_mul_div,← mul_div_assoc,div_lt_iff₀ h.ht]
    norm_num
    linarith only [hc,sq_nonneg b]
  exact embed h.toSound (pruned_cycle h.admissible (r := 28) rfl hb hd' hx
    (div_nonneg (by norm_num) h.ht.le) hpos (h.total_goal ht hn hp) h.vertices h.edges) hg

end
end KWZ.Transition
