module

public import Audit.CertPoints

/-! A line certificate can now be specified by its two different neighbours alone. The point certificates at those neighbours can be replaced independently in the next simultaneous test. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Certificate
open Finset Compare Symbols ForestFill Vectors Matrix
open scoped Classical
open SimpleGraph Boards LeafSupply Catalog
variable {W : Type} [Fintype W] {G : SimpleGraph W} {q K : ℕ} {s : UnitScale} {T : Tables s G q}
    {N h : ℝ} {a : W} {C : Set Model} {m n : ℕ}
    {p : Routing.Plan (Routing.comp T K N) N} {V : Finset (↥p.W)}
variable {r : Region C m p h V}
variable {b : ℕ}
variable {l : Ln r} {z z' : PairAt r l}

def PairAt.check (z : PairAt r l) (hc : Enough m N b) (w : World (↥p.W)) :=
  via (val r.D w) (z.vec hc)=via (val r.D w) (point r hc (z.x false)) ⨯₃
    via (val r.D w) (point r hc (z.x true))

theorem PairAt.cost (z : PairAt r l) (hc : Enough m N b) :
    Cost p.f 9189 (z.check hc) := cross_cost r.D _ _

theorem PairAt.read {P L : Type} {w : World (↥p.W)} {par : P → Option L}
    {hc : Enough m N b} (hs : z.check hc w) (v : View w par)
    (j : L) (i : Bool → P) (hi : i false≠i true)
    (hp : ∀ a, par (i a)=some j)
    (hv : ∀ a, Rel (via (val r.D w) (point r hc (z.x a))) (v.pv (i a))) :
    Rel (via (val r.D w) (z.vec hc)) (v.l j) := by
  rw [show via (val r.D w) (z.vec hc)=_ from hs]
  exact v.points.merge hi (hv false) (hv true) (v.lines.1 j)
    (v.pair (hp false)) (v.pair (hp true))

def pool (z z' : PairAt r l) := used z.x ∪ used z'.x

theorem pool_count (z z' : PairAt r l) : (pool z z').card≤4 := by
  exact (card_union_le _ _).trans ((Nat.add_le_add (few _) (few _)).trans_eq (by simp))

def common (z z' : PairAt r l) : Stars r ↥(pool z z') Unit where
  x := Subtype.val
  j _ := l
  px := Subtype.val_injective
  lj := fun _ _ _ => Subsingleton.elim _ _
  parent _ := some ()
  hit _ := ⟨⟨_,mem_union_left _ (present z.x false)⟩,rfl⟩
  adj := by
    rintro ⟨x,hx⟩ j _
    rcases mem_union.mp hx with hi|hi
    · obtain ⟨a,_,rfl⟩ := Transport.on_image.mp hi
      exact z.adj a
    obtain ⟨a,_,rfl⟩ := Transport.on_image.mp hi
    exact z'.adj a

end Turaudit.Certificate
