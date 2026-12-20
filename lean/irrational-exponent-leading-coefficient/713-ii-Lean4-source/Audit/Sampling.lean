module

public import Audit.CutCap

/-! Sampling from the full vertex set, allowing overlap with the saturated set.
The sampling statement is deterministic and counts all subsets exactly. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Cap
open SimpleGraph Finset
open scoped Classical

variable {V W : Type*} {F : SimpleGraph W} [Fintype V] [DecidableEq V]

theorem induced_bound {G : SimpleGraph V} (hF : Shape F) (h : F.Free G)
    (S : Finset V) {n : ℕ} (hs : S.card ≤ n) :
    (G.edgeFinset ∩ S.sym2).card ≤ extremalNumber n F := by
  have hh : F.Free (G.induce (S : Set V)) := by
    intro hc
    exact h (hc.trans ⟨(SimpleGraph.Embedding.induce _).toCopy⟩)
  have hc : Fintype.card (↥(S : Set V)) ≤ Fintype.card (Fin n) := by
    rw [Fintype.card_fin]
    exact (Fintype.card_coe S).trans_le hs
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le hc
  have hpad := card_edgeFinset_le_extremalNumber (free_map hF.no_isolates hh f)
  rw [Fintype.card_fin] at hpad
  have hem := map_edgeFinset_induce (s := (S : Set V)) (G := G)
  have heq := hem.trans (show _ = G.edgeFinset ∩ S.sym2 from by
    congr 2; ext; simp)
  rw [← heq,card_map]
  have base : (G.induce (S : Set V)).edgeFinset.card ≤ extremalNumber n F := by
    rw [← card_edgeFinset_map f (G.induce (S : Set V))]
    convert hpad using 2
  convert base using 2
  ext e
  simp only [mem_edgeFinset]

theorem sample_subsets (E : Finset (Sym2 V)) (S : Finset V) (hs : 0 < S.card)
    (ht : ∀ e ∈ E, ∃ u : V, ∀ Y : Finset V, u ∈ Y → e ∈ (S ∪ Y).sym2)
    {m : ℕ} (hm : ∀ Y : Finset V, Y.card = S.card → (E ∩ (S ∪ Y).sym2).card ≤ m) :
    S.card * E.card ≤ Fintype.card V * m := by
  let n := Fintype.card V
  let s := S.card
  let U := univ.powersetCard s (α := V)
  have hle : s ≤ n := card_le_univ S
  have hmain : E.card * (n-1).choose (s-1) ≤ n.choose s * m := by
    calc
      _ = ∑ _ ∈ E, (n-1).choose (s-1) := by simp
      _ ≤ ∑ e ∈ E, ∑ Y ∈ U, if e ∈ (S ∪ Y).sym2 then 1 else 0 := by
        apply sum_le_sum
        intro e he
        obtain ⟨u,hu⟩ := ht e he
        have hc := card_filter_powersetCard_subset {u} univ s (subset_univ _)
          (by simpa [s] using hs)
        rw [card_singleton,card_univ] at hc
        rw [← card_filter]
        change (Fintype.card V-1).choose (s-1) ≤ _
        rw [← hc]
        apply card_le_card
        intro Y hY
        obtain ⟨h1,h2⟩ := mem_filter.mp hY
        exact mem_filter.mpr ⟨h1,hu Y (h2 (mem_singleton_self _))⟩
      _ = ∑ Y ∈ U, (E ∩ (S ∪ Y).sym2).card := by
        rw [sum_comm]
        apply sum_congr rfl
        intro Y _
        rw [← card_filter]
        congr 1
      _ ≤ ∑ _ ∈ U, m := sum_le_sum fun Y hY => hm Y (mem_powersetCard.mp hY).2
      _ = n.choose s * m := by simp [U,n]
  have hi : n * (n-1).choose (s-1) = n.choose s * s := by
    have hn : n ≠ 0 := ne_of_gt (lt_of_lt_of_le hs hle)
    have hs' : s ≠ 0 := ne_of_gt hs
    change n * (n-1).choose (s-1) = _
    conv_lhs =>
      lhs
      rw [← Nat.sub_add_cancel (show 1 ≤ n from Nat.pos_of_ne_zero hn)]
    rw [Nat.add_one_mul_choose_eq, Nat.sub_add_cancel (show 1 ≤ n from Nat.pos_of_ne_zero hn),
      Nat.sub_add_cancel (show 1 ≤ s from Nat.pos_of_ne_zero hs')]
  apply Nat.le_of_mul_le_mul_left _ (Nat.choose_pos hle)
  calc
    _ = n * (E.card * (n-1).choose (s-1)) := by
      change n.choose s * (s * E.card) = _
      rw [← mul_assoc,← hi]
      ring
    _ ≤ n * (n.choose s * m) := Nat.mul_le_mul_left _ hmain
    _ = _ := by change _ = n.choose s * (n * m); ring

theorem omitted {B J : SimpleGraph V} (hF : Shape F) (h : F.Free B)
    (hJB : J ≤ B) {D : ℕ}
    (ht : ∀ x y, B.Adj x y → ¬ J.Adj x y → J.degree x = D ∨ J.degree y = D) :
    let s := (saturated J D).card
    let e := B.edgeFinset.card - J.edgeFinset.card
    (s = 0 → e = 0) ∧ s * e ≤ Fintype.card V * extremalNumber (2*s) F := by
  let S := saturated J D
  let E := B.edgeFinset \ J.edgeFinset
  have he : E.card = B.edgeFinset.card - J.edgeFinset.card :=
    card_sdiff_of_subset (edgeFinset_subset_edgeFinset.mpr hJB)
  have hp : ∀ x y, s(x,y) ∈ E → x ∈ S ∨ y ∈ S := by
    intro x y hxy
    rw [show E = _ from rfl,mem_sdiff,mem_edgeFinset,mem_edgeSet,
      mem_edgeFinset,mem_edgeSet] at hxy
    simpa [S,saturated] using ht x y hxy.1 hxy.2
  dsimp only
  rw [← he]
  constructor
  · intro h0
    apply card_eq_zero.mpr
    apply eq_empty_of_forall_notMem
    intro e hmem
    have hf : S = ∅ := card_eq_zero.mp h0
    induction e using Sym2.inductionOn with
    | _ x y => simpa [hf] using hp x y hmem
  · by_cases hs : S.card = 0
    · simp [show (saturated J D).card = 0 from hs]
    apply sample_subsets E S (Nat.pos_of_ne_zero hs)
    · intro e hmem
      induction e using Sym2.inductionOn with
      | _ x y =>
        rcases hp x y hmem with hx|hy
        · exact ⟨y, fun Y hY => mk_mem_sym2_iff.mpr
            ⟨mem_union_left _ hx, mem_union_right _ hY⟩⟩
        · exact ⟨x, fun Y hY => mk_mem_sym2_iff.mpr
            ⟨mem_union_right _ hY,mem_union_left _ hy⟩⟩
    · intro Y hY
      apply le_trans _ (induced_bound hF h (S ∪ Y) ((card_union_le _ _).trans (by
        change S.card + Y.card ≤ 2*S.card
        rw [hY,two_mul])))
      exact card_le_card (inter_subset_inter sdiff_subset (Subset.refl _))

end Turaudit.Cap
