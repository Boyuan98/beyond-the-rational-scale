module

public import Exact.Main
public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent

/-! Negation of the exact universal assertion in google-deepmind/formal-conjectures, FormalConjectures/ErdosProblems/713.lean, blob 58409e507a9fc00d2ff4b2c4a22d8a7e97367bef. The mathematical statement is reproduced from The Formal Conjectures Authors (2026), Apache-2.0, with an outer negation. This file imports no conjecture. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Exact
open Filter SimpleGraph Topology Asymptotics
open scoped Classical

theorem two {m : ℕ} {F : SimpleGraph (Fin m)} (hy : ¬ F.IsAcyclic) :
    2 ≤ F.edgeFinset.card := by
  obtain ⟨x,p,hp⟩ := not_isAcyclic_iff_exists_isCycle.mp hy
  exact le_trans (by decide : 2≤3) (hp.three_le_length.trans hp.isTrail.length_le_card_edgeFinset)

theorem equivalent {f : ℕ → ℝ} {c a : ℝ} (hc : 0<c)
    (h : Tendsto (fun n : ℕ => f n/(n:ℝ)^a) atTop (𝓝 c)) :
    Asymptotics.IsEquivalent atTop f (fun n : ℕ => c*(n:ℝ)^a) := by
  apply Asymptotics.isEquivalent_of_tendsto_one
  have hv := h.div_const c
  rw [div_self hc.ne'] at hv
  refine hv.congr ?_
  intro n
  change f n / (n:ℝ)^a / c = f n / (c*(n:ℝ)^a)
  rw [div_div, mul_comm]

theorem not_erdos_713_ii :
    ¬ (∀ (q : ℕ) (G : SimpleGraph (Fin q)), G.IsBipartite → 2 ≤ G.edgeFinset.card →
      ∀ α c : ℝ, α ∈ Set.Ico 1 2 → 0 < c →
        Asymptotics.IsEquivalent atTop
          (fun n : ℕ => (extremalNumber n G : ℝ))
          (fun n : ℕ => c * (n : ℝ) ^ α) →
        α ∈ Set.range ((↑) : ℚ → ℝ)) := by
  intro H
  obtain ⟨m,F,a,_,hb,_,hy,hi,hl,hu,hc,ht⟩ := one
  exact hi (H m F hb (two hy) a _ ⟨by linarith,by linarith⟩ hc (equivalent hc ht))

end Turaudit.Exact
