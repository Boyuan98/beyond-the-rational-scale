module

public import Audit.RectPivot
public import Audit.RectExcess

/-! Select a pivot by weighted averaging, group the remaining rows, and bound all four new exponents without taking a limit. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Rect
open Finset SimpleGraph
open scoped Classical
variable {W : Type*} [Fintype W] {s : Scale} {J : Reln W} {H D b : ℕ}
    {h g c w z : ℝ}

structure Change (s : Scale) (h g c h' g' c' : ℝ) : Prop where
  hmin : h-c+g/4-1001*s.ε ≤ h'
  hmax : h' ≤ h+s.ε
  cap : h' ≤ 2
  gmax : g' ≤ g+s.ε
  rows : h'+c' ≤ h
  total : 2*h+5*g/4-c-h'-1004*s.ε ≤ h'+g'+c'

theorem Table.narrow (t : Table s J H D h g c) (he : Inputs s J b)
    (q : Shape s h g c w z) (hw : 1/100 ≤ w) (hz : z ≤ 1/1000) :
    ∃ (I : Reln W) (H' D' : ℕ) (h' g' c' : ℝ), Sub I J ∧ Table s I H' D' h' g' c' ∧
      Change s h g c h' g' c' := by
  have hh := t.excess_cycles he q hw hz
  rw [← cycles_rev J,cycles] at hh
  obtain ⟨S,H',_,_,hp,hS,hL⟩ := dyadic univ (fun p => (code (rev J) p).card)
    (fun p => (code (rev J) p).offDiag.card)
    (fun p _ => (code_le _ p).trans (degree_le_card _ _))
    (fun p _ hh => by rw [card_eq_zero.mp hh];simp) he.binsOK hh
  have hm := hL.sub (class_le J S (H:=H') (fun p hs => (hS p hs).1))
  obtain ⟨i,hi⟩ := peak J S (Nat.pos_of_mul_pos_left hm.pos)
  let A := through J S i
  have ha : Sub A J := through_sub J S i
  have hb : Band (rev A) H' := through_band J S i hp hS
  have hl := hm.sub (Nat.mul_le_mul_left H' hi)
  have hed : 0 < edges A := Nat.pos_of_mul_pos_left (Nat.pos_of_mul_pos_left hl.pos)
  obtain ⟨I,D',h',g',c',hs,u,bd,hu⟩ := extend_band he.binsOK hed hb
  have hi' := hs.trans ha
  have hpe : 0 < edges (rev A) := by rw [edges_rev]; exact hed
  have hr : order I ≤ H := (order_le hs).trans ((through_size J S i).trans (t.ptr i))
  have hd := (u.E.lo.sub (edges_cap I u.row)).compare ((t.Hval.hi.sub hr).mul u.Dval.hi)
  have hx := (hm.div le_rfl u.Hval.hi (c:=2*h+2*g+g/4-h'-1001*s.ε) (by linarith)).compare
    (t.pts.sub (show mass J S ≤ paths (rev J) from sum_le_sum_of_subset (subset_univ S)))
  refine ⟨I,H',D',h',g',c',hi',u,⟨by linarith,?_,?_,?_,by linarith,?_⟩⟩
  · exact u.Hval.lo.compare (hb.bound hpe
      (fun i => t.Hval.hi.sub ((deg_mono ha.dual i).trans (t.ptr i))))
  · have h₁ := u.Hval.lo.compare (hb.bound hpe (fun i => (he.ptr i).sub (deg_mono ha.dual i)))
    linarith [s.tiny]
  · exact u.Dval.lo.compare (bd.bound u.E.lo.pos
      (fun x => t.Dval.hi.sub ((deg_mono hi' x).trans (t.row x))))
  · have h₁ := hl.compare (u.Hval.hi.mul (t.P.mul hu))
    linarith

end Turaudit.Rect
