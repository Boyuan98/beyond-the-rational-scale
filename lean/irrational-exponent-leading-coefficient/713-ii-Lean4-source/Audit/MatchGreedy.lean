module

public import Audit.MatchSplit

/-! A maximal independent family under a symmetric conflict relation. For ordinary matchings, each chosen ordered pair removes at most twice the underlying number of values. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Matching
open Finset Pairing Transport
open scoped Classical
variable {P V W : Type*} {K : ℕ} {U : P → Finset (Spell W)} {E : Finset P}
    {x y z a b : P} {S : Finset W} {w u v t : Spell W} {H L R : ℝ}

theorem maximal (E : Finset P) (C : P → Finset P) (d : ℕ)
    (hr : ∀ x∈E, x∈C x) (hs : ∀ x y, x ∈ C y → y ∈ C x) (hd : ∀ x∈E, (C x).card ≤ d) :
    ∃ Y ⊆ E, E.card ≤ Y.card*d ∧ ∀ x∈Y, ∀ y∈Y, x∈C y → x=y := by
  let ok := fun Y : Finset P => ∀ x∈Y, ∀ y∈Y, x∈C y → x=y
  let R := E.powerset.filter ok
  have hu : R.Nonempty := ⟨∅,by simp [R,ok]⟩
  obtain ⟨Y,hy,hm⟩ := exists_max_image R card hu
  obtain ⟨he,hq⟩ := on_filter.mp hy
  have h₁ := mem_powerset.mp he
  refine ⟨Y,h₁,?_,hq⟩
  have hh : E ⊆ Y.biUnion C := by
    intro x hx
    by_contra ha
    have hf (y) (hy : y∈Y) : x∉C y := fun hb => ha (mem_biUnion.mpr ⟨y,hy,hb⟩)
    have hn : x∉Y := fun hj => hf x hj (hr x hx)
    have hi : insert x Y ∈ R := by
      refine on_filter.mpr ⟨mem_powerset.mpr (insert_subset hx h₁),?_⟩
      intro a ha b hb hc
      rcases mem_insert.mp ha with rfl|ha <;> rcases mem_insert.mp hb with he|hb
      · exact he.symm
      · exact (hf b hb hc).elim
      · subst b
        exact (hf a ha (hs _ _ hc)).elim
      · exact hq a ha b hb hc
    have ht := hm _ hi
    rw [card_insert_of_notMem hn] at ht
    omega
  exact (card_le_card hh).trans (card_biUnion_le.trans
    (sum_le_card_nsmul _ _ _ (fun a ha => hd a (h₁ ha))))

def Independent (E : Finset (V × V)) :=
  ∀ x∈E, ∀ y∈E, x.1=y.1 ∨ x.2=y.2 → x=y

theorem Independent.sub {E D : Finset (V × V)} (h : Independent E) (hd : D ⊆ E) :
    Independent D := fun _ hx _ hy => h _ (hd hx) _ (hd hy)

theorem greedy [Fintype V] (I : Finset (V × V)) :
    ∃ Y ⊆ I, I.card ≤ Y.card*(2*Fintype.card V) ∧ Independent Y := by
  let C := fun x : V × V =>
    ({x.1} ×ˢ (univ : Finset V)) ∪ ((univ : Finset V) ×ˢ {x.2})
  have he (x y) : x∈C y ↔ x.1=y.1 ∨ x.2=y.2 := by
    simp only [C,mem_union,mem_product,mem_univ,mem_singleton,and_true,true_and]
  have hh (x) (_ : x∈I) : (C x).card ≤ 2*Fintype.card V := by
    unfold C
    apply (card_union_le _ _).trans
    simp [two_mul]
  obtain ⟨Y,hs,hc,hy⟩ := maximal I C _ (fun x _ => (he x x).mpr (.inl rfl))
    (fun x y hu => (he y x).mpr ((he x y).mp hu |>.imp Eq.symm Eq.symm)) hh
  exact ⟨Y,hs,hc,fun x hx y hy' h => hy x hx y hy' ((he x y).mpr h)⟩

end Turaudit.Matching
