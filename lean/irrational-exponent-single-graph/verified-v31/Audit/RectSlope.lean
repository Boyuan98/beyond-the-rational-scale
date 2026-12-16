module

public import Audit.RectTable

/-! The row-cubic obstruction forces the larger degree onto the point side. This removes the branch in the four-cycle upper estimate. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Rect
open Finset SimpleGraph
open scoped Classical
structure Shape (s : Scale) (h g c w z : ℝ) : Prop where
  hp : w ≤ h
  gp : w ≤ g
  cap : h ≤ 2
  cg : c ≤ g+100*s.ε
  ch : 3*c ≤ h+z

variable {W : Type*} [Fintype W] {s : Scale} {J : Reln W} {H D b : ℕ}
    {h g c w z : ℝ}

theorem Table.slope (t : Table s J H D h g c) (he : Inputs s J b)
    (q : Shape s h g c w z) (hw : 1/100 ≤ w) (hz : z ≤ 1/1000) :
    g < h := by
  by_contra! hg
  have ht := (he.cube (I:=J) (d:=g) (fun _ _ => id) t.E.hi
    (fun x => t.Dval.hi.sub (t.row x))
    (fun i => (t.Hval.hi.relax hg).sub (t.ptr i))).1
  have hl := t.dual.path_lower (by linarith [q.hp,s.tiny])
  rw [rev_rev] at hl
  have hh := ((hl.pow 3).sub (holder J)).compare ((t.R.pow 4).mul ht)
  push_cast at hh
  linarith [q.ch,q.hp,s.tiny]

theorem Table.cycle_upper (t : Table s J H D h g c) (he : Inputs s J b) (hs : g < h) :
    Up s (cycles J) (2*h+3*g/2+c+s.ε) := by
  have ht := (he.cube (I:=J) (d:=h) (fun _ _ => id) t.E.hi
    (fun x => (t.Dval.hi.relax hs.le).sub (t.row x))
    (fun i => t.Hval.hi.sub (t.ptr i))).2
  have hh := (t.pts.mul ht).sub (cauchy (rev J))
  rw [cycles_rev] at hh
  exact hh.square (by linarith [s.ep])

theorem Table.order_caps (t : Table s J H D h g c) (hs : g < h) : D ≤ H := by
  exact Nat.cast_le.mp ((t.Dval.hi.relax hs.le).val.trans t.Hval.lo.val)

end Turaudit.Rect
