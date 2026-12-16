module

public import Audit.IrrationalExplicit
public import Audit.PrimeTransfer

/-! The full two-sided estimate at every sufficiently large order. The finite bipartite obstruction is chosen before both constants and the threshold. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Result
open SimpleGraph Filter Topology
open scoped Classical
theorem paper : PaperGoal := sharp_of_ordinary Aux.ordinary

theorem sharp : OneSharp := one_sharp_of_paper paper

theorem theorem_1_1 :
    ∃ K : ℕ, ∀ k : ℕ, K < k → k.Prime → k ≡ 1 [MOD 117] →
      let a := 2 - (k:ℝ) / (2 * (k:ℝ) - 117 - Real.sqrt 2 / (10^4 * (k:ℝ)))
      Irrational a ∧ 1 < a ∧ a < 3/2 ∧
      ∃ (m : ℕ) (F : SimpleGraph (Fin m)), F.Connected ∧ F.IsBipartite ∧
        (cycleGraph 4).Free F ∧ ¬ F.IsAcyclic ∧
        ∃ (c C : ℝ) (n₀ : ℕ), 0 < c ∧ 0 < C ∧ 1 ≤ n₀ ∧
          ∀ n : ℕ, n₀ ≤ n →
            c * (n:ℝ)^a ≤ (extremalNumber n F:ℝ) ∧
            (extremalNumber n F:ℝ) ≤ C * (n:ℝ)^a := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp all
  refine ⟨max N (10^40),?_⟩
  intro k hk hp hr a
  have hA : Admissible k := ⟨(max_lt_iff.mp hk).2,hp,hr⟩
  obtain ⟨m,F,ho,_,hs⟩ := hN k (max_lt_iff.mp hk).1.le hA
  have ha : a = alpha k := by norm_num [a,alpha,exponent,den,xi,Turaudit.C]
  rw [ha]
  have hb := alpha_bounds (show 119≤k by have := hA.1;omega)
  obtain ⟨c,hc,hl⟩ := hs (Or.inr Aux.ordinary)
  obtain ⟨C,hC,hu⟩ := ho.upper
  obtain ⟨M,hM⟩ := eventually_atTop.mp (hl.and hu)
  exact ⟨ho.irrational,hb.1,hb.2,m,F,ho.shape.1,ho.shape.2.1,
    ho.shape.2.2.1,ho.shape.2.2.2,c,C,max 1 M,hc,hC,le_max_left _ _,
    fun n hn => hM n ((le_max_right _ _).trans hn)⟩

theorem one_graph :
    ∃ (m : ℕ) (F : SimpleGraph (Fin m)) (a : ℝ),
      F.Connected ∧ F.IsBipartite ∧ (cycleGraph 4).Free F ∧ ¬ F.IsAcyclic ∧
      Irrational a ∧ 1 < a ∧ a < 3/2 ∧
      ∃ (c C : ℝ) (N : ℕ), 0 < c ∧ 0 < C ∧ ∀ n ≥ N,
        c * (n:ℝ)^a ≤ (extremalNumber n F:ℝ) ∧
        (extremalNumber n F:ℝ) ≤ C * (n:ℝ)^a := by
  obtain ⟨K,hK⟩ := theorem_1_1
  obtain ⟨k,hp,hk,hr⟩ := choose_k K
  obtain ⟨hi,hl,hu,m,F,hc,hb,h4,hy,c,C,N,hc',hC,_,h⟩ := hK k hk hp hr
  exact ⟨m,F,_,hc,hb,h4,hy,hi,hl,hu,c,C,N,hc',hC,h⟩

end Turaudit.Result
