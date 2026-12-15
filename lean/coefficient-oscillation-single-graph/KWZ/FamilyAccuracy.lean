import KWZ.FamilyTrim
import KWZ.Rare
import KWZ.ShortOrder

/-! # Loss in squared normalization, with a fixed real tolerance -/
namespace KWZ.Family
open SimpleGraph Finset Uniform Stability Equiv Codegree Trim
open scoped Classical
noncomputable section
variable {m : ℕ} {X : Type} [Fintype X] {G F : SimpleGraph X} {ε y : ℝ}

structure Big (m : ℕ) (y ε : ℝ) : Prop where
  pos : 0 < ε
  small : ε ≤ 1
  odd : Odd m
  long : 57 ≤ m
  large : barrier m ≤ y
  margin : (↑(m-1):ℝ)^2 * (4*6*2^40) < ε*y
  cost : 1000000000 * (factor m) ≤ ε*y

lemma Big.base (h : Big m y ε) : 1 ≤ y := by linarith only [barrier_big m,h.large]

lemma Big.absorb (h : Big m y ε) {i j : ℕ} (hi : i < j) {a : ℝ}
    (ha : a ≤ 1000000000 * (factor m)) : a*y^i ≤ ε*y^j := by
  calc
    _ ≤ ε*y*y^i := mul_le_mul_of_nonneg_right (ha.trans h.cost)
      (pow_nonneg (zero_le_one.trans h.base) _)
    _ = ε*y^(i+1) := by rw [pow_succ',mul_assoc]
    _ ≤ ε*y^j := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h.base hi) h.pos.le

lemma Big.scale (h : Big m y ε) (hn : size X = y^4000) : 1 ≤ ε * size X := by
  rw [hn]
  simpa using h.absorb (by decide : 0 < 4000) (a := 1) (by linarith only [factor_big m])

lemma Big.loss (h : Big m y ε) (hn : size X = y^4000) (hf : ScaleData m F (y^2))
    (ht : arcs G ≤ arcs F + 32*(factor m)*y^5999) :
    arcs G ^2 ≤ arcs F ^2 + ε/2 * (size X)^3 := by
  have h₁ : 20 * (arcs G - arcs F) ≤ ε*y^6000 := by
    have he := h.absorb (by decide : 5999 < 6000) (a := 640*(factor m))
      (by linarith only [factor_pos m])
    linarith only [he,ht]
  have hp : 0 ≤ y := zero_le_one.trans h.base
  have h₂ : arcs G + arcs F ≤ 7*y^6000 := by
    have he := mul_le_mul_of_nonneg_right h.small (pow_nonneg hp 6000)
    linarith only [h₁,he,hf.capped,pow_nonneg hp 6000]
  have h₃ := mul_le_mul_of_nonneg_right h₁ (add_nonneg (arcs_nonneg G) (arcs_nonneg F))
  have h₄ := mul_le_mul_of_nonneg_left h₂ (mul_nonneg h.pos.le (pow_nonneg hp 6000))
  rw [hn]
  linarith only [h₃,h₄,mul_nonneg h.pos.le (pow_nonneg hp 12000)]

lemma Big.upper (h : Big m y ε) (hn : size X = y^4000) (hf : ScaleData m F (y^2)) :
    squares F ≤ (3+ε) * (size X)^2 := by
  rw [hn]
  have he := h.absorb (by decide : 7998 < 8000) (a := 2000000000)
    (by linarith only [factor_big m])
  linarith only [he,hf.squares]

lemma Big.cap (h : Big m y ε) (hn : size X = y^4000) (hf : ScaleData m F (y^2)) :
    ∀ x, deg F x ≤ ε * size X := by
  intro x
  rw [hn]
  have he := h.absorb (by decide : 2002 < 4000) (a := 1)
    (by linarith only [factor_big m])
  linarith only [he,hf.cap x]

lemma Big.near (h : Big m y ε) (hn : size X = y^4000) (hf : ScaleData m F (y^2))
    (hl : 3 * (size X)^3 ≤ arcs F ^2 + ε * (size X)^3) :
    Short.Near F ε := by
  refine ⟨h.pos,h.scale hn,h.cap hn hf,?_,?_,?_,h.upper hn hf,hl⟩
  · rw [hn]
    have he := h.absorb (by decide : 7998 < 8000) (a := 1000000000)
      (by linarith only [factor_big m])
    linarith only [he,hf.errors.1]
  · rw [hn]
    have he := h.absorb (by decide : 7998 < 8000) (a := 1000000000)
      (by linarith only [factor_big m])
    linarith only [he,hf.errors.2]
  · rw [hn]
    have he := h.absorb (by decide : 6002 < 8000) (a := 1)
      (by linarith only [factor_big m])
    linarith only [he,hf.arcs]

lemma Big.extract [Nonempty X] (h : Big m y ε) (hn : size X = y^4000) (hg : (H m).Free G)
    (hl : 3 * (size X)^3 ≤ arcs G ^2 + ε/2 * (size X)^3) :
    ∃ F : SimpleGraph X, F ≤ G ∧ Short.Ready F ε := by
  obtain ⟨F,hfg,hf,ht⟩ := trim h.odd h.long hg h.large hn
  refine ⟨F,hfg,h.near hn hf ?_,Short.rare hf h.pos ?_⟩
  · linarith only [hl,h.loss hn hf ht]
  · exact h.margin.trans_le (mul_le_mul_of_nonneg_left (by nlinarith only [h.base]) h.pos.le)

theorem Big.global_upper (h : Big m y ε) (hn : size X = y^4000) (hg : (H m).Free G) :
    arcs G ^2 ≤ (3+2*ε) * (size X)^3 := by
  obtain ⟨F,_,hf,ht⟩ := trim h.odd h.long hg h.large hn
  have hj : arcs F ^2 ≤ size X * squares F := jensen F
  have hu := mul_le_mul_of_nonneg_left (h.upper hn hf) (size_nn X)
  linarith only [hj,hu,h.loss hn hf ht,mul_nonneg h.pos.le (pow_nonneg (size_nn X) 3)]

theorem eventually_big (hm : Odd m) (hl : 57 ≤ m) (hp : 0 < ε) (hs : ε ≤ 1) :
    ∃ N : ℕ, ∀ n ≥ N, Big m (Trim.root n) ε := by
  let L : ℝ := max (barrier m) (max (1000000000 * factor m / ε)
    (((↑(m-1):ℝ)^2 * (4*6*2^40)+1)/ε))
  obtain ⟨N,hN⟩ := exists_nat_gt (L^4000)
  refine ⟨N,fun n hn => ?_⟩
  have h : L ≤ Trim.root n := by
    by_contra! hh
    have ht := pow_le_pow_left₀ (root_nonneg n) hh.le 4000
    rw [← root_order] at ht
    exact (not_lt_of_ge ((Nat.cast_le.mpr hn).trans ht)) hN
  obtain ⟨h₁,h₂⟩ := max_le_iff.mp h
  obtain ⟨h₃,h₄⟩ := max_le_iff.mp h₂
  refine ⟨hp,hs,hm,hl,h₁,?_,?_⟩
  · rw [mul_comm ε]
    linarith only [(div_le_iff₀ hp).mp h₄]
  · rw [mul_comm ε]
    exact (div_le_iff₀ hp).mp h₃

end
end KWZ.Family
