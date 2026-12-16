module

public import Audit.TablePool

/-! A common right projection and two proper colour maps. Projection from a right fibre to the first axis is injective. -/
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

def Pencil.left (P : Pencil G q) (j : W) := P.atLine j 0
def Pencil.right (P : Pencil G q) (j : W) := P.atLine j 1
def Fourth.colour (B : Fourth P) (d : Bool) (j : W) := if d then B.mark j else P.atLine j 2

theorem Pencil.key (hj : j ∈ P.J) (hl : l ∈ P.J)
    (ha : P.left j=P.left l) (hb : P.right j=P.right l) : j=l :=
  P.pair hj hl (i:=0) (t:=1) (by decide) ha hb

theorem Fourth.by_colour (hj : j ∈ B.pool) (hl : l ∈ B.pool) (d : Bool)
    (hc : B.colour d j=B.colour d l) (hi : i≠2) (he : P.atLine j i=P.atLine l i) : j=l := by
  cases d
  · exact P.pair (B.sub hj) (B.sub hl) hi he hc
  · exact B.mark_pair hj hl i he hc

def Pencil.row (P : Pencil G q) (S : Finset W) (x : W) := slice S P.right x

theorem Pencil.row_mem : j ∈ P.row S x ↔ j ∈ S ∧ P.right j=x := FinCount.mem

theorem Pencil.inj_row (hS : S ⊆ P.J) (x : W) : Set.InjOn P.left (P.row S x : Set W) := by
  intro j hj l hl he
  obtain ⟨hj,he₁⟩ := P.row_mem.mp hj
  obtain ⟨hl,he₂⟩ := P.row_mem.mp hl
  exact P.key (hS hj) (hS hl) he (he₁.trans he₂.symm)

theorem Pencil.row_upper (hS : S ⊆ P.J) (x : W) :
    (P.row S x).card ≤ G.degree (P.axis 0) := by
  rw [← G.card_neighborFinset_eq_degree]
  apply card_le_card_of_injOn _ _ (P.inj_row hS x)
  exact fun _ hj => (G.mem_neighborFinset _ _).mpr (P.on_axis (hS (P.row_mem.mp hj).1) 0).symm

theorem Pencil.in_right (hj : j ∈ P.J) : P.right j ∈ G.neighborFinset (P.axis 1) :=
  (G.mem_neighborFinset _ _).mpr (P.on_axis hj 1).symm

end Turaudit.Boards
