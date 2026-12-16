module

public import Audit.SuitableBatch
public import Mathlib.Data.Finset.Sum

/-! Pass from separate budgets for the three types of requests to ordinary local consistency for all conditions together. The assignment type allows a different model for each subcollection. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Suitable
open Finset Vectors Symbols Catalog Matrix
open scoped Classical
variable {K P L : Type} [Field K] {M : Model} {C : Set Model} {b : ℕ}
    {x : P → Vec K} {j : L → Vec K}
    {S S' : Finset P} {T T' : Finset L} {F F' : Finset (Fact K)}

structure Context (C : Set Model) (K : Type) where
  M : Model
  model : M∈C
  a : Assignment K M

abbrev Key (P L K : Type) := P ⊕ L ⊕ Symbols.Fact K

def test (C : Set Model) (x : P → Vec K) (j : L → Vec K) (t : Key P L K) (ω : Context C K) :=
  match t with
  | .inl i => ω.a.point (x i)
  | .inr (.inl l) => ω.a.line (j l)
  | .inr (.inr f) => f.holds ω.a.φ

def conditions (C : Set Model) (x : P → Vec K) (j : L → Vec K) := Set.range (test C x j)

theorem Compatible.keys (h : Compatible C b x j) (T : Finset (Key P L K)) (ht : T.card≤b) :
    ∃ ω, ∀ t∈T, test C x j t ω := by
  obtain ⟨M,hm,a,hx,hj,hf⟩ := h T.toLeft T.toRight.toLeft T.toRight.toRight
    (card_toLeft_le.trans ht) (card_toLeft_le.trans (card_toRight_le.trans ht))
    (card_toRight_le.trans (card_toRight_le.trans ht))
  refine ⟨⟨M,hm,a⟩,?_⟩
  rintro (i|l|f) he
  · exact hx i (mem_toLeft.mpr he)
  · exact hj l (mem_toLeft.mpr (mem_toRight.mpr he))
  · exact hf f (mem_toRight.mpr (mem_toRight.mpr he))

theorem Compatible.cons (h : Compatible C b x j) : Local.Cons (conditions C x j) b := by
  intro T ht hs
  have hh : ∀ i : ↥T, ∃ k, test C x j k=i.val := fun i => ht i.property
  choose k hk using hh
  obtain ⟨ω,hω⟩ := h.keys (ForestFill.used k)
    ((ForestFill.few k).trans (by rw [Fintype.card_coe];exact hs))
  refine ⟨ω,?_⟩
  intro t he
  have hu := hω _ (ForestFill.present k ⟨t,he⟩)
  rw [hk] at hu
  exact hu

end Turaudit.Suitable
