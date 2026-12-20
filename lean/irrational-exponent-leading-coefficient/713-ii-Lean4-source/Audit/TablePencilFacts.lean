module

public import Audit.TablePencil

/-! The three index sets are disjoint automatically, and any two indices determine the witness, by two separate uses of the light-pair condition. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Boards
open SimpleGraph Finset Pairing Low FinCount
open scoped Classical
variable {W : Type*} [Fintype W] {G : SimpleGraph W} {D d q : ℕ}
variable {P : Pencil G q} {j l z : W} {i t : Fin 3}

theorem Pencil.on_axis (hj : j ∈ P.J) (i : Fin 3) :
    G.Adj (P.atLine j i) (P.axis i) := (P.arm j hj i).mid

theorem Pencil.on_line (hj : j ∈ P.J) (i : Fin 3) :
    G.Adj (P.atLine j i) j := (P.arm j hj i).tip

theorem Pencil.index (hj : j ∈ P.J) (i : Fin 3) (ha : G.Adj z (P.axis i))
    (hb : G.Adj z j) : z=P.atLine j i :=
  (P.arm j hj i).lines.unique ha.symm hb.symm (P.on_axis hj i).symm (P.on_line hj i).symm

theorem Pencil.off (hj : j ∈ P.J) (hi : i≠t) : ¬G.Adj (P.atLine j i) (P.axis t) :=
  fun ha => (P.proper j hj i t hi).ne (P.index hj t ha (P.on_line hj i))

theorem Pencil.disjoint (hj : j ∈ P.J) (hl : l ∈ P.J) (hi : i≠t) :
    P.atLine j i ≠ P.atLine l t :=
  fun h => P.off hj hi (by rw [h]; exact P.on_axis hl t)

theorem Pencil.injective (hne : P.J.Nonempty) : Function.Injective P.axis := by
  obtain ⟨j,hj⟩ := hne
  intro i t h
  by_contra hi
  exact P.off hj hi (by rw [← h];exact P.on_axis hj i)

theorem Pencil.unique (hj : j ∈ P.J) (hi : i≠t)
    (h : G.Adj (P.atLine j i) l) (h' : G.Adj (P.atLine j t) l) : j=l :=
  (P.proper j hj i t hi).unique (P.on_line hj i) (P.on_line hj t) h h'

theorem Pencil.pair (hj : j ∈ P.J) (hl : l ∈ P.J) (hi : i≠t)
    (ha : P.atLine j i=P.atLine l i) (hb : P.atLine j t=P.atLine l t) : j=l :=
  P.unique hj hi (by rw [ha]; exact P.on_line hl i) (by rw [hb]; exact P.on_line hl t)

end Turaudit.Boards
