module

public import Audit.CertStars

/-! Distinct roots are tested with a disjoint family in a single view. The model forbids a vanishing cross product between the two distinct points. -/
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

def two {X : Type} (x y : X) (a : Bool) := if a then y else x

theorem two_inj {X : Type} {x y : X} (h : x≠y) : Function.Injective (two x y) := by
  intro i j e
  cases i <;> cases j
  · rfl
  · exact (h e).elim
  · exact (h e.symm).elim
  · rfl

def separate {x y : Pt r} (hn : x≠y) : Stars r Bool Empty where
  x := two x y
  j := Empty.elim
  px := two_inj hn
  lj := fun l => l.elim
  parent _ := none
  hit j := j.elim
  adj _ l := l.elim

theorem point_faithful (r : Region C m p h V) (hc : Enough m N b) :
    Faithful (point r hc) := by
  refine ⟨point_ne hc,?_⟩
  intro x y he
  by_contra hn
  have hs : Small Bool Bool Empty b := by constructor <;> simp
  obtain ⟨w,_,hw,v,hv⟩ := (separate hn).view hc hs
    (cross_zero r.D (point r hc x) (point r hc y)) (by omega)
  exact v.points.different (by decide : false≠true) (hv false) (hv true)
    (hw.mpr he.cross_zero)

structure PairAt (r : Region C m p h V) (l : Ln r) where
  x : Bool → Pt r
  inj : Function.Injective x
  adj : ∀ a, G.Adj (x a).val l.val

variable {l : Ln r}

def PairAt.vec (z : PairAt r l) (hc : Enough m N b) :=
  point r hc (z.x false) ⨯₃ point r hc (z.x true)

theorem PairAt.ne (z : PairAt r l) (hc : Enough m N b) : z.vec hc≠0 :=
  (point_faithful r hc).different (fun h => Bool.false_ne_true (z.inj h))
    (.refl (point r hc (z.x false))) (.refl (point r hc (z.x true)))

end Turaudit.Certificate
