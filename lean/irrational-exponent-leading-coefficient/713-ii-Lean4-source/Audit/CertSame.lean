module

public import Audit.CertRealize

/-! The same-root test merges the two forks at one point. A third fresh fork removes the disjointness condition. No equal point is inserted twice into an injective list. -/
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
variable {x y : Fork r}

def merge (he : x.root=y.root) (ha : Apart x y) : Plot r Bool Unit Empty where
  x := fun _ => x.root
  j := Empty.elim
  px := fun _ _ _ => Subsingleton.elim _ _
  lj := fun j => j.elim
  root _ := ()
  onto := fun _ => ⟨false,rfl⟩
  parent _ := none
  hit j := j.elim
  adj _ l := l.elim
  z i := if i then y else x
  here := by intro i;cases i;exact rfl;exact he.symm
  apart := by
    intro i j hn
    cases i <;> cases j
    · exact (hn rfl).elim
    · exact ha
    · exact ha.symm
    · exact (hn rfl).elim
  avoid := fun _ _ _ l => l.elim

theorem joined (hc : Enough m N b) (he : x.root=y.root) (ha : Apart x y) :
    x.vec≠0 ∧ y.vec≠0 ∧ Rel x.vec y.vec := by
  have hs : Small Bool Unit Empty b := by constructor <;> simp
  have hu := (cross_zero r.D x.vec y.vec).both
    ((vector_zero r.D x.vec).both (vector_zero r.D y.vec))
  obtain ⟨w,_,hw,v,hv⟩ := (merge he ha).realize hc hs hu (by omega)
  have hp := v.points.1 ()
  have hx : Rel (via (val r.D w) x.vec) (v.pv ()) := hv false
  have hy : Rel (via (val r.D w) y.vec) (v.pv ()) := hv true
  have h₁ := mt hw.2.1.mpr (hx.to_ne hp)
  have h₂ := mt hw.2.2.mpr (hy.to_ne hp)
  exact ⟨h₁,h₂,cross_rel h₁ h₂ (hw.1.mp (hx.trans hy.symm).cross_zero)⟩

theorem nonzero (hc : Enough m N b) (x : Fork r) : x.vec≠0 := by
  obtain ⟨z,hz,ha,_⟩ := third hc x x
  exact (joined hc hz ha).2.1

theorem same (hc : Enough m N b) (he : x.root=y.root) : Rel x.vec y.vec := by
  obtain ⟨z,hz,hx,hy⟩ := third hc x y
  exact (joined hc hz hx).2.2.symm.trans (joined hc (hz.trans he) hy).2.2

def point (r : Region C m p h V) (hc : Enough m N b) (x : Pt r) := (fixed r hc x).vec

theorem point_ne (hc : Enough m N b) (x : Pt r) : point r hc x≠0 :=
  nonzero hc _

theorem canonical (hc : Enough m N b) (x : Fork r) : Rel (point r hc x.root) x.vec :=
  same hc (fixed_root hc x.root)

end Turaudit.Certificate
