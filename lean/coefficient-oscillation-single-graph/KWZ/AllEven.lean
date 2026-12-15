import KWZ.FamilyRigidity

/-! # Public statements in the paper's row-length convention -/
namespace KWZ
open Filter Asymptotics SimpleGraph
noncomputable section

abbrev forbidden (ℓ : ℕ) := Family.H (ℓ-1)

lemma length_params {ℓ : ℕ} (he : Even ℓ) (hl : 58 ≤ ℓ) : Odd (ℓ-1) ∧ 57 ≤ ℓ-1 := by
  obtain ⟨k,hk⟩ := he
  exact ⟨⟨k-1,by omega⟩,by omega⟩

lemma forbidden_fixed : forbidden 58 = Fixed.H := Family.same_witness

theorem all_even_oscillation {ℓ : ℕ} (he : Even ℓ) (hl : 58 ≤ ℓ) :
    (forbidden ℓ).IsBipartite ∧ ¬ (forbidden ℓ).IsAcyclic ∧
      ((fun n : ℕ => (extremalNumber n (forbidden ℓ):ℝ)) =Θ[atTop]
        (fun n => (n:ℝ)^((3:ℝ)/2))) ∧
      ¬ ∃ a : ℝ, Tendsto (fun n : ℕ =>
        (extremalNumber n (forbidden ℓ):ℝ) / (n:ℝ)^((3:ℝ)/2)) atTop (nhds a) := by
  obtain ⟨ho,hm⟩ := length_params he hl
  exact Family.oscillation ho hm

theorem all_even_peak {ℓ : ℕ} (he : Even ℓ) (hl : 58 ≤ ℓ) {a : ℕ → ℕ}
    (ha : Tendsto a atTop atTop) :
    Tendsto (fun i => (extremalNumber (a i) (forbidden ℓ):ℝ)/(a i:ℝ)^((3:ℝ)/2))
      atTop (nhds (Real.sqrt 3/2)) ↔
    ∃ j : ℕ → ℕ, (∀ i, 0 < j i) ∧
      (fun i => (a i:ℝ)) ~[atTop] (fun i => (3:ℝ)^(2*j i-1)) := by
  obtain ⟨ho,hm⟩ := length_params he hl
  exact Family.peak_iff ho hm ha

theorem all_even_numeric :
    ∀ ℓ : ℕ, Even ℓ → 58 ≤ ℓ → ∃ K, ∀ k ≥ K,
    4 * (2 * 10^200) * (extremalNumber (3^(2*k)) (forbidden ℓ))^2 + (3^(2*k))^3 ≤
      3 * (2 * 10^200) * (3^(2*k))^3 := by
  intro ℓ he hl
  obtain ⟨ho,hm⟩ := length_params he hl
  obtain ⟨K,hK⟩ := Family.gap_numeric ho hm
  refine ⟨K,fun k hk => ?_⟩
  rw [← trough_power]
  exact hK k hk

lemma trough_size (k : ℕ) : size32 (trough k) = (3:ℝ)^(3*k) := by
  have ht := size32_nonneg (trough k)
  apply (sq_eq_sq₀ ht (by positivity)).mp
  rw [size32_sq,trough_power,Nat.cast_pow,Nat.cast_ofNat,← pow_mul,← pow_mul]
  ring_nf

theorem all_even_limits :
    ∃ ε : ℝ, 0 < ε ∧ ∀ ℓ : ℕ, Even ℓ → 58 ≤ ℓ →
    limsup (fun n => (extremalNumber n (forbidden ℓ):ℝ) / (n:ℝ)^((3:ℝ)/2)) atTop =
        Real.sqrt 3 / 2 ∧
    liminf (fun n => (extremalNumber n (forbidden ℓ):ℝ) / (n:ℝ)^((3:ℝ)/2)) atTop ≤
        Real.sqrt 3 / 2 - ε ∧
    ∃ K : ℕ, ∀ k ≥ K, (extremalNumber (3^(2*k)) (forbidden ℓ):ℝ) / (3:ℝ)^(3*k) ≤
      Real.sqrt 3 / 2 - ε := by
  refine ⟨Fixed.explicitGap,Fixed.explicitGap_pos,?_⟩
  intro ℓ he hl
  obtain ⟨ho,hm⟩ := length_params he hl
  refine ⟨Family.upper_limit ho hm,Family.lower_limit_bound ho hm,?_⟩
  obtain ⟨K,hK⟩ := eventually_atTop.mp (Family.even_limit_bound ho hm)
  refine ⟨K,fun k hk => ?_⟩
  rw [← trough_power,← trough_size]
  exact hK k hk

theorem uniform_rigidity {η : ℝ} (hη : 0 < η) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ ℓ : ℕ, Even ℓ → 58 ≤ ℓ → ∃ N : ℕ, ∀ {X : Type} [Fintype X]
      (G : SimpleGraph X) [DecidableRel G.Adj], N ≤ Fintype.card X → (forbidden ℓ).Free G →
      Real.sqrt 3/2 - δ ≤ (G.edgeFinset.card:ℝ) / (Fintype.card X:ℝ)^((3:ℝ)/2) →
      ∃ i : ℕ, 0 < i ∧ |(Fintype.card X:ℝ) / (3:ℝ)^(2*i-1) - 1| < η := by
  obtain ⟨δ,hδ,hd⟩ := Family.rigidity hη
  refine ⟨δ,hδ,?_⟩
  intro ℓ he hl
  obtain ⟨ho,hm⟩ := length_params he hl
  exact hd (ℓ-1) ho hm

end
end KWZ
