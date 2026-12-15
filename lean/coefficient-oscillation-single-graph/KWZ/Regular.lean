import KWZ.Trim
import KWZ.Certificate

/-! # From near equality to locally regular pairs
Both rounds of the estimate use the same ordered incidence calculation.
-/
namespace KWZ.Extract
open SimpleGraph Finset Fixed Transition Codegree Uniform
open scoped Classical
noncomputable section
variable {X : Type} [Fintype X] {G : SimpleGraph X} {ε : ℝ}

structure Near (G : SimpleGraph X) (ε : ℝ) : Prop where
  free : H.Free G
  pos : 0 < ε
  scale : 1 ≤ ε * size X
  sparse : ∀ x, deg G x ≤ ε * size X
  paths : W G ≤ ε * (size X)^2
  pairs : I G ≤ ε * (size X)^2
  few : arcs G ≤ ε * (size X)^2
  upper : squares G ≤ (3+ε) * (size X)^2
  lower : 3 * (size X)^3 ≤ arcs G ^ 2 + ε * (size X)^3

def basic (G : SimpleGraph X) (p : X × X) := Live p ∧ r G p = 3

def deepen (G : SimpleGraph X) (P : X × X → Prop) (p : X × X) :=
  P p ∧ ∀ q, Codegree.joined G p q → P q

def regular (G : SimpleGraph X) := deepen G (basic G)
def eligible (G : SimpleGraph X) := deepen G (regular G)

lemma Near.square_min [Nonempty X] (h : Near G ε) :
    3 * (size X)^2 ≤ squares G + ε * (size X)^2 := by
  have hh : arcs G ^2 ≤ size X * squares G := jensen G
  apply le_of_mul_le_mul_left _ (size_pos X)
  linarith only [h.lower,hh]

lemma pay_basic (G : SimpleGraph X) (p : X × X) :
    r G p + pay (¬ basic G p) 1 ≤
      3 + pay (big G p) (r G p) + pay (¬Live p) (r G p) := by
  by_cases hp : Live p
  · rw [pay_no (not_not.mpr hp),add_zero]
    by_cases hh : big G p
    · rw [pay_yes hh]
      linarith only [pay_le (¬basic G p) (by norm_num : (0:ℝ) ≤ 1)]
    · rw [pay_no hh,add_zero]
      have he := live_three hp hh
      by_cases hs : r G p = 3
      · simp [basic,hp,hs]
      · have hn : r G p < 3 := lt_of_le_of_ne he hs
        rw [r_nat] at hn
        have h₂ : Stability.coCount G p < 3 := by exact_mod_cast hn
        have h₃ : r G p ≤ 2 := by rw [r_nat]; exact_mod_cast (show Stability.coCount G p ≤ 2 by omega)
        linarith only [h₃,pay_le (¬basic G p) (by norm_num : (0:ℝ) ≤ 1)]
  · rw [pay_yes hp]
    linarith only [pay_le (¬basic G p) (by norm_num : (0:ℝ) ≤ 1),pay_nonneg (big G p) (r_nn G p)]

lemma Near.basic_bad [Nonempty X] (h : Near G ε) :
    num (fun p => ¬basic G p) ≤ 3 * ε * (size X)^2 := by
  have hs := sum_le_sum (s := univ) fun p _ => pay_basic G p
  simp only [sum_add_distrib,path_total,diag_sum,sum_const,card_univ,Fintype.card_prod,
    nsmul_eq_mul,Nat.cast_mul] at hs
  change squares G + num (fun p => ¬basic G p) ≤ size X * size X * 3 + W G + arcs G at hs
  linarith only [hs,h.paths,h.few,h.square_min]

def missed (G : SimpleGraph X) (P : X × X → Prop) (p q : X × X) :=
  r G p = 3 ∧ Codegree.joined G p q ∧ ¬P q

lemma missed_at (G : SimpleGraph X) (P : X × X → Prop) (q : X × X) :
    num (fun p => missed G P p q) ≤ pay (big G q)
      (num fun p => Codegree.joined G p q ∧ r G p = 3) + 9 * pay (¬P q) 1 := by
  by_cases hp : P q
  · have hn := pay_nonneg (big G q)
      (num_nn (fun p => Codegree.joined G p q ∧ r G p = 3))
    simpa [missed,hp,num] using hn
  rw [pay_yes hp]
  by_cases hh : big G q
  · rw [pay_yes hh]
    apply le_add_of_le_of_nonneg _ (by norm_num)
    exact num_mono fun _ h => ⟨h.2.1,h.1⟩
  rw [pay_no hh]
  by_cases hq : Live q
  · have h₁ : num (fun p => missed G P p q) ≤ r G q ^ 2 :=
      (num_mono fun _ h => (join_flip _ _ _).mp h.2.1).trans (joined_le G q)
    exact h₁.trans ((pow_le_pow_left₀ (r_nn G q) (live_three hq hh) 2).trans (by norm_num))
  · simp [num,missed,Codegree.joined,hq]

lemma deepen_bound (G : SimpleGraph X) (P : X × X → Prop) (hh : ∀ p, P p → basic G p) :
    num (fun p => ¬deepen G P p) ≤ 10 * num (fun p => ¬P p) + I G := by
  have he (p : X × X) :
      pay (¬deepen G P p) 1 ≤ pay (¬P p) 1 + num (missed G P p) := by
    apply pay_test (add_nonneg (pay_nonneg _ zero_le_one) (num_nn _))
    intro hn
    by_cases hp : P p
    · have ht : ¬ ∀ q, Codegree.joined G p q → P q := fun h => hn ⟨hp,h⟩
      push Not at ht
      obtain ⟨q,hq,hu⟩ := ht
      exact le_add_of_nonneg_of_le (pay_nonneg _ zero_le_one)
        (num_one (x := q) ⟨(hh p hp).2,hq,hu⟩)
    · rw [pay_yes hp]; exact le_add_of_nonneg_right (num_nn _)
  have hx := sum_le_sum (s := univ) fun p _ => he p
  have hy := sum_le_sum (s := univ) fun q _ => missed_at G P q
  rw [sum_add_distrib] at hx
  rw [sum_add_distrib,← mul_sum] at hy
  have hswap : ∑ p, num (missed G P p) = ∑ q, num (fun p => missed G P p q) := by
    unfold num
    exact sum_comm
  rw [hswap] at hx
  unfold I num at *
  linarith only [hx,hy]

lemma Near.eligible_bad [Nonempty X] (h : Near G ε) :
    rate (fun p => ¬eligible G p) ≤ 400*ε := by
  have h₁ : num (fun p => ¬regular G p) ≤ 10*num (fun p => ¬basic G p) + I G :=
    deepen_bound G (basic G) (fun _ => id)
  have h₂ : num (fun p => ¬eligible G p) ≤ 10*num (fun p => ¬regular G p) + I G :=
    deepen_bound G (regular G) (fun _ hp => hp.1)
  rw [rate,div_le_iff₀ (size_pos _),size_prod]
  linarith only [h₁,h₂,h.basic_bad,h.pairs,mul_nonneg h.pos.le (sq_nonneg (size X))]

lemma Near.degrees [DecidableRel G.Adj] (h : Near G ε)
    (he : (Stability.precision:ℝ)*ε ≤ 1) :
    Stability.NearDegree (Stability.degrees G) := by
  let d := Stability.degrees G
  have hl : ((3*(Stability.precision:ℝ)-1)*(Fintype.card X:ℝ)^3) ≤
      (Stability.precision:ℝ)*(Stability.total d:ℝ)^2 := by
    rw [show (Stability.total d:ℝ) = arcs G from arcs_deg.symm]
    have h₁ := mul_le_mul_of_nonneg_left h.lower (Nat.cast_nonneg (α := ℝ) Stability.precision)
    have h₂ := mul_le_mul_of_nonneg_right he (pow_nonneg (size_nn X) 3)
    unfold size at *
    linarith only [h₁,h₂]
  have hu : (Stability.precision:ℝ)*(Stability.mass d:ℝ) ≤
      (3*(Stability.precision:ℝ)+1)*(Fintype.card X:ℝ)^2 := by
    rw [show (Stability.mass d:ℝ) = squares G from squares_deg.symm]
    have h₁ := mul_le_mul_of_nonneg_left h.upper (Nat.cast_nonneg (α := ℝ) Stability.precision)
    have h₂ := mul_le_mul_of_nonneg_right he (sq_nonneg (size X))
    unfold size at *
    linarith only [h₁,h₂]
  constructor
  · unfold Stability.precision at hl ⊢
    norm_num at hl ⊢
    exact_mod_cast hl
  · exact_mod_cast hu

end
end KWZ.Extract
