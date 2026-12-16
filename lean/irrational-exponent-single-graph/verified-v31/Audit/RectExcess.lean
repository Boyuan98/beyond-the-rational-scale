module

public import Audit.RectBalance

/-! Finite excess of four-cycles and its consequence for the profile. This estimate will also be applied to each restricted graph. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Rect
open Finset SimpleGraph
open scoped Classical
variable {W : Type*} [Fintype W] {s : Scale} {J : Reln W} {H D b : ℕ}
    {h g c w z : ℝ}

theorem Table.excess_cycles (t : Table s J H D h g c) (he : Inputs s J b)
    (q : Shape s h g c w z) (hw : 1/100 ≤ w) (hz : z ≤ 1/1000) :
    Down s (cycles J) (2*h+2*g+g/4-1000*s.ε) := by
  rcases s.alternative (cycles J) (2*h+2*g+g/4-1000*s.ε) with hc|hc
  · exact hc
  have hs := t.slope he q hw hz
  let u := g/4-500*s.ε
  have hk : s.ε ≤ g-c+u := by unfold u;linarith [q.cg,s.tiny,q.gp]
  obtain ⟨ha,ha'⟩ := s.cut (h-c+u) (by linarith)
  obtain ⟨hd,hd'⟩ := s.cut (g-c+u) hk
  have hl : ⌊s.N^(g-c+u)⌋₊ ≤ ⌊s.N^(h-c+u)⌋₊ :=
    Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le s.one.le (by linarith))
  obtain ⟨U,X,Y,M,hp,hx,hy,hb,hm⟩ := he.force (I:=J) (fun _ _ => id) t.ptr t.row
    (t.order_caps hs) hl t.Hval.lo.pos (t.Hval.hi.relax q.cap)
  have hu := t.witness_lower he q hw hz (hc.div hx ha' (by unfold u;linarith)) hp
  have hM := steps_upper t.Hval.hi t.P ha hd he.colour (by linarith [q.gp]) le_rfl hm
  exact False.elim (t.unbalanced he q hw (hc.div hy hd' (by unfold u;linarith)) hM hu hb)

theorem Table.required (t : Table s J H D h g c) (he : Inputs s J b)
    (q : Shape s h g c w z) (hw : 1/100 ≤ w) (hz : z ≤ 1/1000) :
    3*g/4 ≤ c+1001*s.ε := by
  have h₁ := t.excess_cycles he q hw hz
  have h₂ := t.cycle_upper he (t.slope he q hw hz)
  linarith [h₁.compare h₂]

end Turaudit.Rect
