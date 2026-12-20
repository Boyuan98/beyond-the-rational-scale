module

public import Exact.Erdos713
public import Audit.OrdinaryHosts

/-! Restatement in ordinary edge counts using injective maps and no library-specific notion of containment in the conclusion. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Exact
open SimpleGraph Filter Real Topology
open scoped Classical

theorem ordinary :
    ∃ K : ℕ, ∀ k : ℕ, K < k → k.Prime → k ≡ 1 [MOD 117] →
      let a := 2 - (k:ℝ)/(2*(k:ℝ)-117-Real.sqrt 2/(10^4*(k:ℝ)))
      let c := (a-1)^(a-1)/a^a
      Irrational a ∧ 4/3 < a ∧ a < 3/2 ∧ 0<c ∧
      ∃ (m : ℕ) (F : SimpleGraph (Fin m)),
        F.Connected ∧ F.IsBipartite ∧ 2 ≤ F.edgeFinset.card ∧
        (¬ ∃ f : Fin 4 → Fin m, Function.Injective f ∧
          ∀ x y, (cycleGraph 4).Adj x y → F.Adj (f x) (f y)) ∧
        (∃ (v : Fin m) (p : F.Walk v v), p.IsCycle) ∧
        ∀ ε : ℝ, 0<ε → ∃ N : ℕ, 1≤N ∧ ∀ n : ℕ, N≤n →
          (∃ G : SimpleGraph (Fin n),
            (¬ ∃ f : Fin m → Fin n, Function.Injective f ∧
              ∀ x y, F.Adj x y → G.Adj (f x) (f y)) ∧
            (c-ε)*(n:ℝ)^a < (G.edgeFinset.card:ℝ)) ∧
          (∀ G : SimpleGraph (Fin n), (c+ε)*(n:ℝ)^a ≤ (G.edgeFinset.card:ℝ) →
            ∃ f : Fin m → Fin n, Function.Injective f ∧
              ∀ x y, F.Adj x y → G.Adj (f x) (f y)) := by
  obtain ⟨K,hK⟩ := all_large
  refine ⟨K,?_⟩
  intro k hk hp hr a c
  obtain ⟨hi,hl,hu,hc,m,F,hF,hb,h4,hy,ht⟩ := hK k hk hp hr
  refine ⟨hi,hl,hu,hc,m,F,hF,hb,two hy,mt (Result.copy_iff _ _).mpr h4,
    not_isAcyclic_iff_exists_isCycle.mp hy,?_⟩
  intro ε hε
  have h₁ := (tendsto_order.mp ht).1 (c-ε) (by change c-ε<c;linarith)
  have h₂ := (tendsto_order.mp ht).2 (c+ε) (by change c<c+ε;linarith)
  obtain ⟨N,hN⟩ := eventually_atTop.mp (h₁.and h₂)
  refine ⟨max 1 N,le_max_left _ _,?_⟩
  intro n hn
  obtain ⟨hl',hu'⟩ := hN n ((le_max_right _ _).trans hn)
  have hn' : 0<n := (le_max_left _ _).trans hn
  have hn'' : (0:ℝ)<(n:ℝ)^a := by positivity
  obtain ⟨G,hG,hge⟩ := Result.attained hy n
  refine ⟨⟨G,mt (Result.copy_iff _ _).mpr hG,
    ((lt_div_iff₀ hn'').mp hl').trans_le (by exact_mod_cast hge)⟩,?_⟩
  intro J hJ
  apply (Result.copy_iff _ _).mp
  apply IsContained.of_extremalNumber_lt_card_edgeFinset
  rw [Fintype.card_fin]
  exact_mod_cast ((div_lt_iff₀ hn'').mp hu').trans_le hJ

end Turaudit.Exact
