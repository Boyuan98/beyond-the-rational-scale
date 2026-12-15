import KWZ.Equidist

/-! # Degree and codegree assumptions for the four-step test
No freeness assertion is made for H₄.
-/
namespace KWZ.Short
open SimpleGraph Finset Transition Codegree Uniform Extract
open scoped Classical
noncomputable section
variable {X : Type} [Fintype X] {G : SimpleGraph X} {ε : ℝ}

structure Near (G : SimpleGraph X) (ε : ℝ) : Prop where
  pos : 0 < ε
  scale : 1 ≤ ε * size X
  sparse : ∀ x, deg G x ≤ ε * size X
  paths : W G ≤ ε * (size X)^2
  pairs : I G ≤ ε * (size X)^2
  few : arcs G ≤ ε * (size X)^2
  upper : squares G ≤ (3+ε) * (size X)^2
  lower : 3 * (size X)^3 ≤ arcs G ^ 2 + ε * (size X)^3

lemma Near.square_min [Nonempty X] (h : Near G ε) :
    3 * (size X)^2 ≤ squares G + ε * (size X)^2 := by
  have hh : arcs G ^2 ≤ size X * squares G := jensen G
  apply le_of_mul_le_mul_left _ (size_pos X)
  linarith only [h.lower,hh]

lemma Near.basic_bad [Nonempty X] (h : Near G ε) :
    num (fun p => ¬basic G p) ≤ 3 * ε * (size X)^2 := by
  have hs := sum_le_sum (s := univ) fun p _ => pay_basic G p
  simp only [sum_add_distrib,path_total,diag_sum,sum_const,card_univ,Fintype.card_prod,
    nsmul_eq_mul,Nat.cast_mul] at hs
  change squares G + num (fun p => ¬basic G p) ≤ size X * size X * 3 + W G + arcs G at hs
  linarith only [hs,h.paths,h.few,h.square_min]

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
end KWZ.Short
