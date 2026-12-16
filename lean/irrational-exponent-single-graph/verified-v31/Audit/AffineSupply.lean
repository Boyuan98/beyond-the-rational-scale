module

public import Audit.IncEdges
public import Audit.LineBudget
public import Audit.AuxCover

/-! Exact, uniform supply from a concrete affine realisation.
Constructing the geometrically irreducible set Y and supplying enough
points on its twist are NOT proved here. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Affine
open SimpleGraph
open scoped Classical

variable {M : GraphClass} {k j a J p₀ : ℕ}

def Realises (M : GraphClass) (k j a : ℕ) : Prop :=
  ∃ (K : Type) (_ : Field K) (_ : Fintype K) (P L : Finset (K × K)),
    Fintype.card K = q k j a ∧ P.card = size k j a ∧ L.card = lines k j a ∧
      M _ (coded P L)

theorem realise (hk : 240 ≤ k) (hj : 0 < j) (ha : 2 ≤ a) (h : Realises M k j a) :
    ∃ v : ℕ, ∃ G : SimpleGraph (Fin v), v ≤ 2*size k j a ∧ M v G ∧
        (1/8:ℝ)*(size k j a:ℝ)^alphaJ k j ≤ G.edgeFinset.card := by
  obtain ⟨K,iK,fK,P,L,hK,hP,hL,hM⟩ := h
  have hh : 119 ≤ k := by omega
  have h₁ := line_count hh hj ha
  have h₂ := mixing_margin hk hj ha
  have hp : 0 < P.card := by rw [hP]; exact pow_pos (by omega : 0 < a) _
  have hq := coded_lower P L hp (by rw [hP,hL]; exact h₁.2)
    (by rw [hK,hP];exact h₂)
  refine ⟨_,coded P L,?_,hM,?_⟩
  · rw [Fintype.card_sum,Fintype.card_coe,Fintype.card_coe,hP,hL]
    omega
  rw [hK,hP] at hq
  rw [exact_power hh hj (by omega : 0 < a)]
  exact (le_of_eq (by ring)).trans hq

theorem supply (hk : 240 ≤ k) (hJ : 0 < J)
    (h : ∀ j, J ≤ j → ∀ p, GoodPrime k p₀ (period k j) p → Realises M k j p) :
    Supply M k J p₀ (1/8) := by
  intro j hj p hp
  obtain ⟨v,G,hv,hM,he⟩ := realise hk (hJ.trans_le hj) hp.1.two_le (h j hj p hp)
  exact ⟨v,G,by omega,hM,he⟩

theorem extended (hk : 240 ≤ k) (hJ : 0 < J)
    (h : ∀ j, J ≤ j → ∀ r p, Aux.GoodPower k p₀ (period k j) r p →
        Realises M k j (p^r)) :
    Aux.ExtendedSupply M k J p₀ (1/8) := by
  intro j hj r p hp
  have ha := hp.2.1.two_le.trans (Nat.le_self_pow hp.1.ne' p)
  obtain ⟨v,G,hv,hM,he⟩ := realise hk (hJ.trans_le hj) ha (h j hj r p hp)
  exact ⟨v,G,by omega,hM,he⟩

end Turaudit.Affine
