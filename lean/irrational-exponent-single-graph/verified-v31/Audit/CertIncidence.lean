module

public import Audit.CertLineSame

/-! Incidence is verified without a new joint tree at two roots. Use the given point as a neighbour of the line and change only the representative of that line. -/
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

def lineVec (r : Region C m p h V) (hc : Enough m N b) (l : Ln r) :=
  (Classical.choice (neighbours hc l)).vec hc

theorem line_ne (hc : Enough m N b) (l : Ln r) : lineVec r hc l≠0 :=
  PairAt.ne _ hc

theorem incident (hc : Enough m N b) (x : Pt r) (l : Ln r) (ha : G.Adj x.val l.val) :
    lineVec r hc l ⬝ᵥ point r hc x=0 := by
  obtain ⟨z,hz⟩ := through hc ha
  have he : Rel (lineVec r hc l) (z.vec hc) := line_same hc _ _
  apply (he.dot (.refl _)).mpr
  rw [PairAt.vec,hz,dotProduct_comm,dot_self_cross]

def lineCheck (z : PairAt r l) (hc : Enough m N b) (w : World (↥p.W)) :=
  z.check hc w ∧ ∀ v, Rel (via (val r.D w) (z.vec hc)) v →
      v≠0 → Rel (via (val r.D w) (lineVec r hc l)) v

theorem lineCost (z : PairAt r l) (hc : Enough m N b) : Cost p.f 30630 (lineCheck z hc) :=
  (z.cost hc).both (move_cost r.D (line_same hc _ z) (line_ne hc l))

theorem to_line {P L : Type} {w : World (↥p.W)} {par : P → Option L}
    {hc : Enough m N b} (hs : lineCheck z hc w) (v : View w par)
    (j : L) (i : Bool → P) (hi : i false≠i true)
    (hp : ∀ a, par (i a)=some j)
    (hv : ∀ a, Rel (via (val r.D w) (point r hc (z.x a))) (v.pv (i a))) :
    Rel (via (val r.D w) (lineVec r hc l)) (v.l j) :=
  hs.2 _ (PairAt.read hs.1 v j i hi hp hv) (v.lines.1 j)

end Turaudit.Certificate
