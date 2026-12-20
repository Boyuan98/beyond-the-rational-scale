module

public import Audit.CertOverlap

/-! A forest request has a separate index for certificates and for point roots. Surjectivity lets one point have several certificates. Distinct point roots and distinct line roots are kept injective. -/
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

structure Plot (r : Region C m p h V) (I P L : Type) where
  x : P → Pt r
  j : L → Ln r
  px : Function.Injective x
  lj : Function.Injective j
  root : I → P
  onto : Function.Surjective root
  parent : P → Option L
  hit : ∀ l, ∃ x, parent x=some l
  adj : ∀ i l, parent i=some l → G.Adj (x i).val (j l).val
  z : I → Fork r
  here : ∀ i, (z i).root=x (root i)
  apart : ∀ i j, i≠j → Apart (z i) (z j)
  avoid : ∀ i a d l, fields T d ((z i).arm a).e ≠ (j l).val

variable {I P L : Type}
variable {d : Plot r I P L}

def Plot.tipLeaf (d : Plot r I P L) (e : I × Bool) := (array d.z e).e

def Plot.name (d : Plot r I P L) (z : (I × Bool) × Bool) : ↥p.W :=
  if z.2 then (array d.z z.1).c.val else (array d.z z.1).b.val

theorem Plot.place (d : Plot r I P L) (z : (I × Bool) × Bool) :
    Plant.point p (d.name z)=tip d.tipLeaf z := by
  rcases z with ⟨e,a⟩
  cases a
  · exact (array d.z e).hb
  · exact (array d.z e).hc

theorem Plot.distinct (d : Plot r I P L) : Function.Injective d.name := by
  intro z w he
  have hu := congrArg (Plant.point p) he
  rw [d.place,d.place] at hu
  by_cases h : z.1=w.1
  · rcases z with ⟨e,a⟩
    rcases w with ⟨e',a'⟩
    change e=e' at h
    subst e'
    have hn := right_ne (array d.z e).mem
    cases a <;> cases a'
    · rfl
    · exact (hn hu).elim
    · exact (hn hu.symm).elim
    · rfl
  rw [tip_field T,tip_field T d.tipLeaf w] at hu
  exact (array_sep d.apart _ _ h _ _ hu).elim

theorem Plot.unique (d : Plot r I P L) (i : Fin 6) :
    Function.Injective (fields T i ∘ d.tipLeaf) :=
  fun e e' he => Classical.byContradiction fun hn => array_sep d.apart e e' hn i i he

end Turaudit.Certificate
