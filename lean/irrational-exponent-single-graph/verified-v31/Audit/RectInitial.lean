module

public import Audit.RectBuild
public import Audit.RectSlope

/-! A counterexample to the uniform second moment gives the initial profile with quantitative margins. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Rect
open Finset SimpleGraph
open scoped Classical
variable {W : Type*} [Fintype W] {s : Scale} {J : Reln W} {b : ℕ}

theorem initial_profile (he : Inputs s J b)
    (hs : Up s (order (rev J)) (2/3+10*s.ε))
    (hc : Down s (∑ x, deg J x^2) (2-10*s.ε)) :
    ∃ (I : Reln W) (H D : ℕ) (h g c : ℝ), Sub I J ∧ Table s I H D h g c ∧
      Shape s h g c (3/10) (500*s.ε) := by
  obtain ⟨A,D,ha,hd,hw,hl⟩ := square_band he.binsOK hc
  obtain ⟨B,H,g,h,c,hb,t,bh,hu⟩ := extend_band (J:=rev A) he.binsOK
    (by rw [edges_rev];exact hw) hd
  have hi : Sub (rev B) J := hb.dual.trans ha
  refine ⟨rev B,H,D,h,g,c,hi,t.dual,?_⟩
  rw [edges_rev] at hu
  have h₁ := hl.compare (hu.mul t.Hval.hi)
  have h₂ := t.Dval.lo.compare
    (bh.bound t.E.lo.pos (fun x => (he.ptr x).sub (deg_mono hi.dual x)))
  have h₃ := (t.E.lo.sub (edges_cap B bh.cap)).compare
    ((hs.sub (order_le hi.dual)).mul t.Dval.hi)
  have h₄ := t.nonneg
  constructor <;> linarith [s.ep,s.tiny]

end Turaudit.Rect
