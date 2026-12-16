module

public import Audit.TableFourth

/-! Incidence and disjointness for the fourth axis. A right index equal to the origin would give two intersections of light lines. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Boards
open SimpleGraph Finset Pairing Low FinCount
open scoped Classical
variable {W : Type*} [Fintype W] {G : SimpleGraph W} {D d q : ℕ}
variable {P : Pencil G q} {j l z : W} {i t : Fin 3}
variable {B : Fourth P}

def Fourth.origin (B : Fourth P) := P.atLine B.line 1

theorem Fourth.sub (B : Fourth P) : B.pool ⊆ P.J :=
  fun j hj => (P.meets.mp (B.good j hj)).1

theorem Fourth.here (hj : j ∈ B.pool) : B.mark j ∈ P.marked j :=
  (P.meets.mp (B.good j hj)).2.2.1

theorem Fourth.there (hj : j ∈ B.pool) : B.mark j ∈ P.marked B.line :=
  (P.meets.mp (B.good j hj)).2.2.2.1

theorem Fourth.light (hj : j ∈ B.pool) : Boards.light G j B.line :=
  (P.meets.mp (B.good j hj)).2.2.2.2

theorem Fourth.off (hj : j ∈ B.pool) (i : Fin 3) :
    ¬ G.Adj (B.mark j) (P.axis i) := P.mark_off (B.sub hj) (B.here hj) i

theorem Fourth.no_axis (hj : j ∈ B.pool) (hl : l ∈ P.J) (i : Fin 3) :
    B.mark j ≠ P.atLine l i :=
  fun h => B.off hj i (by rw [h]; exact P.on_axis hl i)

theorem Fourth.marked (hj : j ∈ B.pool) : G.Adj (B.mark j) j := (P.mark_mem.mp (B.here hj)).1

theorem Fourth.on_line (hj : j ∈ B.pool) : G.Adj (B.mark j) B.line :=
  (P.mark_mem.mp (B.there hj)).1

theorem Fourth.axes_off (hj : j ∈ B.pool) (i : Fin 3) :
    ¬ G.Adj (P.atLine j i) B.line := by
  intro he
  exact B.no_axis hj (B.sub hj) i
    ((B.light hj).unique (B.marked hj).symm (B.on_line hj).symm
      (P.on_line (B.sub hj) i).symm he.symm)

theorem Fourth.not_origin (hj : j ∈ B.pool) (i : Fin 3) :
    P.atLine j i ≠ B.origin :=
  fun he => B.axes_off hj i (by rw [he];exact P.on_line B.valid 1)

theorem Fourth.mark_pair (hj : j ∈ B.pool) (hl : l ∈ B.pool) (i : Fin 3)
    (he : P.atLine j i=P.atLine l i) (hc : B.mark j=B.mark l) : j=l :=
  ((P.mark_mem.mp (B.here hj)).2 i).unique (P.on_line (B.sub hj) i) (B.marked hj)
    (by rw [he];exact P.on_line (B.sub hl) i) (by rw [hc];exact B.marked hl)

end Turaudit.Boards
