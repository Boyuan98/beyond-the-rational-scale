import KWZ.NetMark
import KWZ.FamilyGrid

/-!
# Reusing the trace inequality at length ℓ-2
The loss from two colors is a fixed constant; all factors depending on
the forbidden length occur only in the starting order.
-/
namespace KWZ.Short
open SimpleGraph Finset Uniform Transition KWZ.Walk Codegree
open scoped Classical
noncomputable section
variable {X : Type} [Fintype X] [Nonempty X] {G : SimpleGraph X} {D ε b z : ℝ}
    {k r : ℕ}

lemma bridge_cycle (he : k = 2*r+2) (hc : Cap G D) (hD : 1 ≤ D) (hp : 0 < ε)
    (hb : 0 < b) (hd : (size X)^2 ≤ b^k)
    (ht : (k:ℝ)^2 * (4*6*2^40*D*b^2) < ε * size X)
    (hr : ε < rate (spoiled G)) :
    ∃ c : X → Bool, Cycle (bridge G c) resident (packet G) k := by
  obtain ⟨c,hc'⟩ := color_exists hr
  let g : X × X → ℝ := fun _ => ε/(2^34 * (size X)^2)
  let δ := 2^40*D/(ε*size X)
  have hn := size_pos X
  have hu : 0 < D := by linarith
  have hsize : (Fintype.card (X × X):ℝ) ≤ b^k := by
    rw [Fintype.card_prod,Nat.cast_mul,← sq]
    exact hd
  have hh : 2*∑ x, g x < ∑ x, row (bridge G c) x := by
    apply lt_of_lt_of_le _ (bridge_total G c)
    have hsum : 2*∑ x, g x = ε / 2^33 := by
      unfold g
      rw [sum_const,card_univ,nsmul_eq_mul,Fintype.card_prod,Nat.cast_mul]
      change 2 * (size X * size X * _) = _
      field_simp
    rw [hsum,div_lt_iff₀ (by norm_num)]
    linarith only [hc',hp]
  have hδ : 0 ≤ δ := by unfold δ;positivity
  have hx : (k:ℝ)^2 * (4*6*δ*b^2) < 1 := by
    unfold δ
    rw [← mul_div_assoc,div_mul_eq_mul_div,← mul_div_assoc,div_lt_iff₀ (by positivity)]
    linarith only [ht]
  have hy (u : X × X) : 30*D / (size X)^3 ≤ δ * g u := by
    unfold δ g
    rw [div_mul_div_comm, div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [show 0 < D*ε*(size X)^3 by positivity]
  refine ⟨c,pruned_cycle (admissible G c) he hb hsize hx hδ
    (fun _ => by unfold g;positivity) hh ?_ ?_⟩
  · intro x u
    exact (bridge_diffuse hc hD c x u (fun _ y _ => x ∈ resident y)
      (fun _ _ h => .inl h)).trans (hy u)
  · intro x u
    exact (bridge_diffuse hc hD c x u (fun _ _ e => x ∈ packet G e)
      (fun _ _ h => .inr h)).trans (hy u)

theorem many_spoiled {m : ℕ} (hg : Family.ScaleData m G z) (hp : 0 < ε)
    (he : k = 2*r+2) (hk : 56 ≤ k) (hb : (k:ℝ)^2 * (4*6*2^40) < ε*z)
    (hr : ε < rate (spoiled G)) :
    ∃ c : X → Bool, Cycle (bridge G c) resident (packet G) k := by
  apply bridge_cycle he hg.cap (one_le_pow₀ hg.base) hp (pow_pos hg.pos 80) _ _ hr
  · rw [size,hg.size,← pow_mul,← pow_mul]
    exact hg.power (by omega)
  · rw [size,hg.size]
    have hh := mul_lt_mul_of_pos_right hb (pow_pos hg.pos 1161)
    have hh' := mul_le_mul_of_nonneg_left (hg.power (by decide : 1162 ≤ 2000)) hp.le
    linarith only [hh,hh']

end
end KWZ.Short
