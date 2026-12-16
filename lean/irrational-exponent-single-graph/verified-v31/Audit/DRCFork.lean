module

public import Audit.DRCAvailable

/-! Many allowed incidences on a common line pool force a fresh fork even after a prescribed set is excluded. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Pairs
open Finset SimpleGraph Cubic Glue
open scoped Classical
variable {W U V P L : Type*} {M : Block U V} {G : SimpleGraph W}
    {Z A : Finset W} {r p b : ℕ}

def onPool (G : SimpleGraph W) (A : Finset W) (x : W) := A.filter fun i => G.Adj x i

theorem enough (S : Finset W) (hs : S.card ≤ b) (hr : 2*b ≤ r)
    (h : ∀ x ∈ Z, r ≤ (onPool G A x).card)
    (hp : A.card ≤ p) (hx : b*r+2*p < Z.card*r) :
    ∃ i ∈ A \ S, 1 < ((Z \ S).filter fun x => G.Adj x i).card := by
  have ht : 2*p < (Z \ S).card*r := by
    have hh : Z.card ≤ b+(Z \ S).card := by have := le_card_sdiff S Z; omega
    have hm := Nat.mul_le_mul_right r hh
    rw [add_mul] at hm
    omega
  have hn : (Z \ S).card*r ≤ 2*∑ i ∈ A \ S, ((Z \ S).filter fun x => G.Adj x i).card := by
    rw [Count.exchange (A \ S) (Z \ S) G.Adj,mul_sum,
      show (Z \ S).card*r=∑ _ ∈ Z \ S,r by simp]
    apply sum_le_sum
    intro x hx
    have he : (onPool G A x) \ S ⊆ (A \ S).filter (G.Adj x) := by
      intro i hi
      obtain ⟨hi,ho⟩ := mem_sdiff.mp hi
      obtain ⟨ha,had⟩ := mem_filter.mp hi
      exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨ha,ho⟩,had⟩
    have hu := (le_card_sdiff S (onPool G A x)).trans (card_le_card he)
    have hv := h x (sdiff_subset hx)
    have h₁ : r ≤ 2*((A \ S).filter (G.Adj x)).card := by omega
    exact h₁
  by_contra! hh
  have he : (∑ i ∈ A \ S, ((Z \ S).filter fun x => G.Adj x i).card) ≤ p := by
    apply le_trans (sum_le_card_nsmul _ _ _ hh)
    simpa using (card_le_card (show A \ S ⊆ A from sdiff_subset)).trans hp
  omega

theorem pack (hr : 2*b ≤ r) (h : ∀ x ∈ Z, r ≤ (onPool G A x).card)
    (hp : A.card ≤ p) (hx : b*r+2*p < Z.card*r) :
    Sample.valid b (fork G (fun x => x ∈ Z)) := by
  intro S hs
  obtain ⟨i,hi,hh⟩ := enough S hs hr h hp hx
  obtain ⟨x,hx,y,hy,hne⟩ := one_lt_card.mp hh
  obtain ⟨hx,ha⟩ := mem_filter.mp hx
  obtain ⟨hy,hb⟩ := mem_filter.mp hy
  refine ⟨![x,y,i],⟨sdiff_subset hx,sdiff_subset hy,ha,hb⟩,
    vec_inj (p:=(x,y,i)) ⟨hne,ha.ne,hb.ne⟩,?_⟩
  intro j
  fin_cases j
  · exact (mem_sdiff.mp hx).2
  · exact (mem_sdiff.mp hy).2
  · exact (mem_sdiff.mp hi).2

variable [Fintype U] [Fintype V] [Fintype P] [Fintype L] {I : P → L → Prop}
theorem pool_bound (hf : (final (triple M) I).Free G)
    (hr : 2*avoidSize M I ≤ r) (h : ∀ x ∈ Z, r ≤ (onPool G A x).card)
    (hp : A.card ≤ p) (hx : ∀ u ∈ full Z, extend M G (avoidSize M I) u) :
    Z.card*r ≤ avoidSize M I*r+2*p := by
  by_contra! hl
  obtain ⟨x,_⟩ := card_pos.mp (Nat.pos_of_mul_pos_right ((Nat.zero_le _).trans_lt hl))
  have : Nonempty W := ⟨x⟩
  exact hf (reserve_forks M I _ (pack hr h hp hl) (all_good hx))

end Turaudit.Pairs
