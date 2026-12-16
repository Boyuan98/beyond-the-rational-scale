module

public import Audit.TablePencilFacts

/-! Mark neighbours avoiding broad pairs with all three internal points. This also keeps the marked points off all three frame lines. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Boards
open SimpleGraph Finset Pairing Low FinCount
open scoped Classical
variable {W : Type*} [Fintype W] {G : SimpleGraph W} {D d q : ℕ}
variable {P : Pencil G q} {j l z : W} {i t : Fin 3}

def Pencil.marked (P : Pencil G q) (j : W) := G.neighborFinset j \
  (univ.biUnion fun i => excluded G 2 (P.atLine j i) j)

theorem Pencil.mark_mem :
    z ∈ P.marked j ↔ G.Adj z j ∧ ∀ i, light G (P.atLine j i) z := by
  rw [Pencil.marked,mem_sdiff,mem_neighborFinset,G.adj_comm]
  constructor
  · rintro ⟨ha,hb⟩
    exact ⟨ha,fun i he => hb (mem_biUnion.mpr ⟨i,mem_univ _,
      mem_filter.mpr ⟨(G.mem_neighborFinset _ _).mpr ha.symm,he⟩⟩)⟩
  · rintro ⟨ha,hb⟩
    refine ⟨ha,fun he => ?_⟩
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp he
    exact hb i (mem_filter.mp hi).2

theorem Pencil.mark_off (hj : j ∈ P.J) (hz : z ∈ P.marked j) (i : Fin 3) :
    ¬ G.Adj z (P.axis i) := by
  obtain ⟨ha,hb⟩ := P.mark_mem.mp hz
  exact fun he => (hb i).ne (P.index hj i he ha).symm

theorem Pencil.mark_lower (hj : j ∈ P.J) :
    G.degree j ≤ (P.marked j).card + 3*q := by
  let E := fun i => excluded G 2 (P.atLine j i) j
  have he : (univ.biUnion E).card ≤ 3*q := by
    refine card_biUnion_le.trans ?_
    simpa using sum_le_card_nsmul univ (fun i => (E i).card) q
      (fun i _ => few_excluded G 2 (P.on_line hj i) (P.arm j hj i).few)
  have hu := le_card_sdiff (univ.biUnion E) (G.neighborFinset j)
  rw [card_neighborFinset_eq_degree] at hu
  change G.degree j - (univ.biUnion E).card ≤ (P.marked j).card at hu
  omega

def Pencil.pairs (P : Pencil G q) := choices P.J P.marked

theorem Pencil.pair_count (P : Pencil G q) (hd : ∀ x, d + 3*q ≤ G.degree x) :
    P.J.card*d ≤ P.pairs.card :=
  choices_ge _ _ le_rfl fun j hj => Nat.le_of_add_le_add_right ((hd j).trans (P.mark_lower hj))

end Turaudit.Boards
