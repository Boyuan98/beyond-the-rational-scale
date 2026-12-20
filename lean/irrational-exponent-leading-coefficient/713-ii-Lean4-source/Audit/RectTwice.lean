module

public import Audit.RectInitial
public import Audit.RectNarrow

/-! Two restrictions. The growing difference g-c replaces comparison of ratios, including at the endpoint. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Rect
open Finset SimpleGraph
open scoped Classical
variable {s : Scale} {h g c h' g' c' w z : ℝ}

theorem Change.gain (d : Change s h g c h' g' c') :
    g-c+g/4-1004*s.ε ≤ g'-c' := by linarith [d.rows,d.total]

theorem Change.next (d : Change s h g c h' g' c') (q : Shape s h g c w z)
    (hs : g < h) (hw : 1/100 ≤ w) :
    Shape s h' g' c' (w/4-1200*s.ε) (z+4200*s.ε) := by
  constructor
  · linarith [q.gp,q.cg,d.hmin,s.ep]
  · linarith [q.gp,q.cg,d.total,d.rows,d.hmax,s.ep]
  · exact d.cap
  · linarith [q.gp,q.cg,d.gain,s.tiny]
  · linarith [q.cg,q.ch,d.hmin,d.rows,s.ep]

variable {W : Type*} [Fintype W] {J : Reln W} {b : ℕ}

theorem Inputs.no_profile (he : Inputs s J b)
    (hs : Up s (order (rev J)) (2/3+10*s.ε))
    (hc : Down s (∑ x, deg J x^2) (2-10*s.ε)) : False := by
  obtain ⟨I,_,_,_,_,_,hi,t,q⟩ := initial_profile he hs hc
  have e := he.restrict hi
  have w₀ : (1:ℝ)/100 ≤ 3/10 := by norm_num
  have z₀ : 500*s.ε ≤ 1/1000 := by linarith [s.tiny]
  obtain ⟨I',_,_,_,_,_,hi',t',d⟩ := t.narrow e q w₀ z₀
  have q' := d.next q (t.slope e q w₀ z₀) w₀
  have e' := e.restrict hi'
  have w₁ : 1/100 ≤ 3/10/4-1200*s.ε := by linarith [s.tiny]
  have z₁ : 500*s.ε+4200*s.ε ≤ 1/1000 := by linarith [s.tiny]
  obtain ⟨I'',_,_,_,_,_,hi'',t'',d'⟩ := t'.narrow e' q' w₁ z₁
  have q'' := d'.next q' (t'.slope e' q' w₁ z₁) w₁
  have h₂ := t''.required (e'.restrict hi'') q'' (by linarith [s.tiny]) (by linarith [s.tiny])
  linarith only [h₂,d.gain,d'.gain,q.cg,q.gp,d'.gmax,s.tiny]

theorem Inputs.second (he : Inputs s J b)
    (hs : Up s (order (rev J)) (2/3+10*s.ε)) :
    (∑ x, (deg J x:ℝ)^2) < s.N^(2-10*s.ε) := by
  by_contra! hh
  apply he.no_profile hs
  constructor
  simpa only [Nat.cast_sum,Nat.cast_pow] using hh

end Turaudit.Rect
