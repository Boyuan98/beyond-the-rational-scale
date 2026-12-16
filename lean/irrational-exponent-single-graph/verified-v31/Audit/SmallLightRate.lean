module

public import Audit.SmallLight
public import Audit.RateSaving

/-! When the pair multiplicity exponent equals r, use the state-first bound. The strict saving is 1−3r or better. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Small
open Finset SimpleGraph Pairing Filter PowScale Real Topology
open scoped Classical
variable {b : Base} {X B D F Y : ℕ → ℕ} {u r d f t : ℝ}

theorem side_rate (hr : 0<r) (hr' : r<1/3) (ht : 2≤t) (hd : r≤d)
    (hu : t-1≤u) (hf : t-1≤f) (hn : 1/2<u-d)
    (hx : UpperRate b X (t-u)) (hb : UpperRate b B d)
    (hy : UpperRate b Y (t-d)) (hz : UpperRate b F f) (hw : UpperRate b D r) :
    Saving b (fun i => debitAt (X i) (B i) (Y i) (F i) (D i)) (t+f) := by
  have h₁ := ((hx.pow 2).mul (hb.mul hb)).save (c:=t+f) (by push_cast;linarith)
  have h₂ := (hy.mul hz).save (c:=t+f) (by linarith)
  apply (h₁.sum h₂).sum
  rcases hd.eq_or_lt with hh|hh
  · have hv := ((hx.pow 2).mul ((hw.pow 2).mul hb)).save (c:=t+f) (by push_cast;linarith)
    exact hv.sub (Eventually.of_forall fun _ => min_le_right _ _)
  · have hv := ((hy.mul hz).mul hw).save (c:=t+f) (by linarith)
    exact hv.sub (Eventually.of_forall fun _ => min_le_left _ _)

end Turaudit.Small
