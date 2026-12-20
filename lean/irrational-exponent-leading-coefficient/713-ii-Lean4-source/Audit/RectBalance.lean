module

public import Audit.RectPrices
public import Audit.RectSlope

/-! The two discarded sets and the surviving steps cannot account for all the qualifying witnesses under a four-cycle deficit. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Rect
open Finset SimpleGraph
open scoped Classical
variable {W : Type*} [Fintype W] {s : Scale} {J : Reln W} {H D b X Y U M : ℕ}
    {g h c w z : ℝ}

theorem Table.witness_lower (t : Table s J H D h g c) (he : Inputs s J b)
    (q : Shape s h g c w z) (hw : 1/100 ≤ w) (hz : z ≤ 1/1000)
    (hx : Up s X (h+2*g+c-499*s.ε))
    (ha : paths (rev J) ≤ U + order (rev J)*(8*b*H+2*order (rev J)) + X) :
    Down s U (h+2*g+c-8*s.ε) := by
  have hv := ((s.cost (by decide : 8 ≤ 100)).mul
    (he.blocks.sub (by omega : b ≤ 4*b+2))).mul t.Hval.hi
  have ht := (s.cost (by decide : 2 ≤ 100)).mul t.P
  have hb := hv.sum ht (c:=h+g-40*s.ε)
    (by linarith [s.tiny,q.gp]) (by linarith [q.ch,q.hp,s.tiny])
  have hu := (t.path_lower (by linarith [s.tiny,q.gp])).keep ha hx
    (c:=h+2*g+c-6*s.ε) (by linarith [s.ep]) (by linarith [s.ep])
  exact hu.keep le_rfl (t.P.mul hb) (by linarith [s.ep]) (by linarith [s.ep])

theorem Table.unbalanced (t : Table s J H D h g c) (he : Inputs s J b)
    (q : Shape s h g c w z) (hw : 1/100 ≤ w)
    (hy : Up s Y (2*h+g+c-499*s.ε))
    (hm : Up s M (3*h+4*g+c-900*s.ε)) (hu : Down s U (h+2*g+c-8*s.ε))
    (hb : U^3 ≤ 16*order (rev J)^2*
      (M+9*((edges J+Y)*(H*D^3))+3*((order (rev J)*H^3)*(D^2*(4*b+2))))) :
    False := by
  have hey := t.E.hi.add hy (by linarith [q.hp,s.tiny] : h+g+c ≤ 2*h+g+c-499*s.ε) le_rfl
  have h₁ := (s.cost (by decide : 9 ≤ 100)).mul
    (hey.mul (t.Hval.hi.mul (t.Dval.hi.pow 3)))
  have h₂ := (s.cost (by decide : 3 ≤ 100)).mul
    ((t.P.mul (t.Hval.hi.pow 3)).mul ((t.Dval.hi.pow 2).mul he.blocks))
  have h₃ := hm.sum h₁ (c:=3*h+4*g+c-450*s.ε)
    (by linarith [s.ep]) (by push_cast;linarith [s.ep])
  have h₄ := h₃.sum h₂ (c:=3*h+4*g+c-400*s.ε)
    (by linarith [s.ep]) (by push_cast;linarith [q.gp,s.tiny])
  have h₅ := ((s.cost (by decide : 16 ≤ 100)).mul (t.P.pow 2)).mul h₄
  exact (hu.pow 3).false_of (h₅.sub hb) (by push_cast;linarith [s.ep])

end Turaudit.Rect
