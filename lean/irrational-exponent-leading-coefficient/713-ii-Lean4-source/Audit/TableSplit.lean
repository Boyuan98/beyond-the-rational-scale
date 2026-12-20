module

public import Audit.TableRight

/-! Split the pool independently at each right index. Witnessing lines are globally disjoint across the two tables. -/
@[expose] public section
set_option autoImplicit false
set_option exponentiation.threshold 50000
noncomputable section
namespace Turaudit.Boards
open SimpleGraph Finset Pairing Low FinCount
open scoped Classical
variable {W : Type*} [Fintype W] {G : SimpleGraph W} {D d q : ℕ}
variable {P : Pencil G q} {j l z : W} {i t : Fin 3}
variable {B : Fourth P}
variable {s : UnitScale} {x y a b : W} {S U : Finset W}

structure Split (B : Fourth P) (V : Finset W) (d : ℕ) where
  lines : Bool → Finset W
  sub : ∀ i, lines i ⊆ B.pool
  disj : Disjoint (lines false) (lines true)
  deg : ∀ i x, x ∈ V → d ≤ (P.row (lines i) x).card

theorem Fourth.split (V : Finset W) (h : ∀ x ∈ V, 2*d ≤ (P.row B.pool x).card) :
    Nonempty (Split B V d) := by
  have hh : ∀ x ∈ V, ∃ A ⊆ P.row B.pool x, A.card=d := by
    intro x hx
    exact exists_subset_card_eq (by have := h x hx;omega)
  choose! A ha hd using hh
  let C : Bool → W → Finset W := fun i x => if i then P.row B.pool x \ A x else A x
  have sub : ∀ i x, x ∈ V → C i x ⊆ P.row B.pool x := by
    intro i x hx
    cases i
    · exact ha x hx
    · exact sdiff_subset
  have size : ∀ i x, x ∈ V → d ≤ (C i x).card := by
    intro i x hx
    cases i
    · exact (hd x hx).ge
    · apply le_trans _ (le_card_sdiff (A x) (P.row B.pool x))
      rw [hd x hx]
      have := h x hx
      omega
  let L := fun i => V.biUnion (C i)
  refine ⟨⟨L,?_,?_,?_⟩⟩
  · intro i j hj
    obtain ⟨x,hx,hj⟩ := mem_biUnion.mp hj
    exact (P.row_mem.mp (sub i x hx hj)).1
  · rw [Finset.disjoint_left]
    intro j hj hk
    obtain ⟨x,hx,hj⟩ := mem_biUnion.mp hj
    obtain ⟨y,hy,hk⟩ := mem_biUnion.mp hk
    have he : x=y := (P.row_mem.mp (sub false x hx hj)).2.symm.trans
      (P.row_mem.mp (sub true y hy hk)).2
    subst y
    exact (mem_sdiff.mp hk).2 hj
  · intro i x hx
    apply (size i x hx).trans
    apply card_le_card
    intro j hj
    exact P.row_mem.mpr ⟨mem_biUnion.mpr ⟨x,hx,hj⟩,(P.row_mem.mp (sub i x hx hj)).2⟩

theorem Data.split (h : Data s G q) (hb : s.M 2 1809 ≤ B.pool.card) :
    ∃ V : Finset W, s.M 1 802 ≤ V.card ∧ Nonempty (Split B V (s.M 1 801)) := by
  refine ⟨_,h.right hb,Fourth.split _ ?_⟩
  exact fun _ hx => (s.step _ (by decide) (show 801<802 by decide)).trans (mem_filter.mp hx).2

end Turaudit.Boards
