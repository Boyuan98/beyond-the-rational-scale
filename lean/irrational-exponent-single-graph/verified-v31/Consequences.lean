module

public import Audit.IrrationalSharp

/-! The two consequences in the introduction, retaining the same witness as in
Theorem 1.1. No conclusion on the leading coefficient at the critical power. -/
@[expose] public section
set_option autoImplicit false
noncomputable section

namespace Turaudit.Result
open SimpleGraph Filter Topology
open scoped Classical

theorem ratio_high {f : ℕ → ℝ} {a b : ℝ}
    (hn : ∀ n, 0 ≤ f n) (hu : Upper f a) (hab : a < b) :
    Tendsto (fun n : ℕ => f n / (n:ℝ)^b) atTop (𝓝 0) := by
  obtain ⟨C,_,h⟩ := hu
  have hlim : Tendsto (fun n : ℕ => C * (n:ℝ)^(-(b-a))) atTop (𝓝 0) := by
    simpa only [Function.comp_apply,mul_zero] using
      (((tendsto_rpow_neg_atTop (sub_pos.mpr hab)).comp
        (tendsto_natCast_atTop_atTop (R:=ℝ))).const_mul C)
  refine squeeze_zero' (Eventually.of_forall fun n =>
    div_nonneg (hn n) (Real.rpow_nonneg (Nat.cast_nonneg n) b)) ?_ hlim
  filter_upwards [h,eventually_gt_atTop (0:ℕ)] with n he hp
  have hpos : (0:ℝ)<n := by exact_mod_cast hp
  rw [neg_sub,Real.rpow_sub hpos,← mul_div_assoc]
  exact div_le_div_of_nonneg_right he (by positivity)

theorem ratio_low {f : ℕ → ℝ} {a b : ℝ} (hl : Lower f a) (hba : b < a) :
    Tendsto (fun n : ℕ => f n / (n:ℝ)^b) atTop atTop := by
  obtain ⟨c,hc,h⟩ := hl
  have hlim : Tendsto (fun n : ℕ => c * (n:ℝ)^(a-b)) atTop atTop :=
    ((tendsto_rpow_atTop (sub_pos.mpr hba)).comp
      (tendsto_natCast_atTop_atTop (R:=ℝ))).const_mul_atTop hc
  refine tendsto_atTop_mono' atTop ?_ hlim
  filter_upwards [h,eventually_gt_atTop (0:ℕ)] with n he hp
  have hpos : (0:ℝ)<n := by exact_mod_cast hp
  change c * (n:ℝ)^(a-b) ≤ f n / (n:ℝ)^b
  rw [Real.rpow_sub hpos,← mul_div_assoc]
  exact div_le_div_of_nonneg_right he (by positivity)

theorem same_graph_limits :
    ∃ K : ℕ, ∀ k : ℕ, K < k → k.Prime → k ≡ 1 [MOD 117] →
      let a : ℝ := 2 - (k:ℝ) / (2 * (k:ℝ) - 117 - Real.sqrt 2 / (10^4 * (k:ℝ)))
      Irrational a ∧ 1 < a ∧ a < 3/2 ∧
      ∃ (m : ℕ) (F : SimpleGraph (Fin m)), F.Connected ∧ F.IsBipartite ∧
        (cycleGraph 4).Free F ∧ ¬ F.IsAcyclic ∧
        (∃ (c C : ℝ) (N : ℕ), 0 < c ∧ 0 < C ∧ 1 ≤ N ∧ ∀ n ≥ N,
          c * (n:ℝ)^a ≤ (extremalNumber n F:ℝ) ∧
          (extremalNumber n F:ℝ) ≤ C * (n:ℝ)^a) ∧
        Tendsto (fun n : ℕ => Real.log (extremalNumber n F:ℝ) / Real.log (n:ℝ))
          atTop (𝓝 a) ∧
        (∀ b : ℝ, a < b →
          Tendsto (fun n : ℕ => (extremalNumber n F:ℝ) / (n:ℝ)^b) atTop (𝓝 0)) ∧
        (∀ b : ℝ, b < a →
          Tendsto (fun n : ℕ => (extremalNumber n F:ℝ) / (n:ℝ)^b) atTop atTop) ∧
        (∀ q : ℚ,
          (a < (q:ℝ) ∧ Tendsto (fun n : ℕ => (extremalNumber n F:ℝ) / (n:ℝ)^(q:ℝ))
            atTop (𝓝 0)) ∨
          ((q:ℝ) < a ∧ Tendsto (fun n : ℕ => (extremalNumber n F:ℝ) / (n:ℝ)^(q:ℝ))
            atTop atTop)) := by
  obtain ⟨K,hK⟩ := theorem_1_1
  refine ⟨K,?_⟩
  intro k hk hp hr a
  obtain ⟨hi,h₁,h₂,m,F,hc,hb,h₄,hy,c,C,N,hc',hC,hN,he⟩ := hK k hk hp hr
  have hl : Lower (ex F) a :=
    ⟨c,hc', (eventually_ge_atTop N).mono fun n h => (he n h).1⟩
  have hu : Upper (ex F) a :=
    ⟨C,hC, (eventually_ge_atTop N).mono fun n h => (he n h).2⟩
  have high := fun b => ratio_high (f:=ex F) (b:=b) (fun _ => Nat.cast_nonneg _) hu
  have low := fun b => ratio_low (b:=b) hl
  refine ⟨hi,h₁,h₂,m,F,hc,hb,h₄,hy,⟨c,C,N,hc',hC,hN,he⟩,theta_rate hl hu,
    high,low,?_⟩
  intro q
  have hne : a ≠ (q:ℝ) := hi.ne_rat q
  rcases lt_or_gt_of_ne hne with h|h
  · exact Or.inl ⟨h,high _ h⟩
  · exact Or.inr ⟨h,low _ h⟩

end Turaudit.Result
