module

public import Audit.FourWalks

/-! Given the middle right index and the first left index, each equality between the two pairs of colours forbids at most one second left index. The equality at the middle also excludes identical left indices. -/
@[expose] public section
set_option autoImplicit false
set_option exponentiation.threshold 50000
noncomputable section
namespace Turaudit.Boards
open SimpleGraph Finset Pairing Low FinCount
open scoped Classical
variable {W : Type*} {U : Latin W} {V X Y : Finset W} {x y z a b : W} {d D r t : ℕ}

def turn (x z : W) (i : Bool) := if i then z else x

def Latin.forbidden (U : Latin W) (x y z a : W) (p : Bool × Bool) :=
  (U.common y z).filter fun b => U.ink (turn x z p.1) a = U.ink (turn y z p.2) b

theorem Latin.turn_edge (hb : b ∈ U.common y z) (i : Bool) : U.edge (turn y z i) b := by
  cases i
  · exact (Latin.common_mem.mp hb).1
  · exact (Latin.common_mem.mp hb).2

theorem Latin.single (U : Latin W) (x y z a : W) (p : Bool × Bool) :
    (U.forbidden x y z a p).card ≤ 1 := by
  apply card_le_one.mpr
  intro b hb c hc
  obtain ⟨hb,he⟩ := mem_filter.mp hb
  obtain ⟨hc,hf⟩ := mem_filter.mp hc
  exact U.row (Latin.turn_edge hb p.2) (Latin.turn_edge hc p.2) (he.symm.trans hf)

def Latin.safe (U : Latin W) (x y z a : W) :=
  U.common y z \ univ.biUnion (U.forbidden x y z a)

theorem Latin.safe_count (U : Latin W) (x y z a : W) :
    (U.common y z).card ≤ (U.safe x y z a).card + 4 := by
  let F := U.forbidden x y z a
  have he : (univ.biUnion F).card ≤ 4 := by
    apply card_biUnion_le.trans
    simpa using sum_le_card_nsmul univ (fun p => (F p).card) 1 (fun p _ => U.single x y z a p)
  have ht := le_card_sdiff (univ.biUnion F) (U.common y z)
  change (U.common y z).card - (univ.biUnion F).card ≤ (U.safe x y z a).card at ht
  omega

theorem Latin.fresh (hb : b ∈ U.safe x y z a) (i j : Bool) :
    U.ink (turn x z i) a ≠ U.ink (turn y z j) b := by
  obtain ⟨hb,he⟩ := mem_sdiff.mp hb
  exact fun h => he (mem_biUnion.mpr ⟨(i,j),mem_univ _,mem_filter.mpr ⟨hb,h⟩⟩)

theorem Latin.different (hb : b ∈ U.safe x y z a) : a≠b :=
  fun h => Latin.fresh hb true true (by rw [h];rfl)

end Turaudit.Boards
