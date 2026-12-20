module

public import Audit.RichForcing
public import Audit.RichThin

/-! Explicit finite margins for both alternatives in §14.4. The exponent t here is the original support exponent, before taking the minimum. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Rich
open Finset SimpleGraph Cubic Rect Real
open scoped Classical
variable {W : Type*} {x : Scale} {u v a r s f t : ℝ} {A B M n K m : ℕ}

theorem compare (hu : Up x A u) (hv : Down x B v) (h : u≤v) : A≤B :=
  Nat.cast_le.mp ((hu.relax h).val.trans hv.val)

def cut (x : Scale) (u : ℝ) := ⌊x.N^u⌋₊

def baseRate (t r a : ℝ) := min t (r-a)
def wanted (t r a : ℝ) := 2*t+r-2*a
def tune (x : Scale) := cut x (2*x.ε)

structure Margins (x : Scale) (t r a s f : ℝ) : Prop where
  nonneg : 0 ≤ a
  cap : r ≤ 2
  rich : 100*x.ε ≤ f
  small : f ≤ s
  row : 100*x.ε ≤ r-3*a
  gain : 100*x.ε ≤ baseRate t r a-3*a+f-s

structure Setup (x : Scale) (n K m : ℕ) : Prop where
  block : Up x (K+2) x.ε
  demand : Up x (Cubic.demand n K) x.ε
  colours : Up x (640*4^(K+3)) x.ε
  len : n+1=2*(m+1)
  walk : Pairing.Ready m (1/(tune x:ℝ)) (x.N^(4:ℝ))

theorem tuned (x : Scale) : Up x (tune x) (2*x.ε) ∧ Down x (tune x) x.ε := by
  obtain ⟨hu,hl⟩ := x.cut (2*x.ε) (by linarith [x.ep])
  exact ⟨hu,hl.relax (by linarith)⟩

theorem Setup.walk_at (h : Setup x n K m) (hm : Up x M u) (hu : u ≤ 2) :
    Pairing.Ready m (1/(tune x:ℝ)) ((M:ℝ)^2) := by
  apply h.walk.relax
  have hc := (hm.pow 2).relax (b:=4) (by push_cast; linarith)
  simpa only [Nat.cast_pow] using hc.val

theorem Margins.support (h : Margins x t r a s f) :
    100*x.ε ≤ baseRate t r a ∧ baseRate t r a ≤ 2 ∧ baseRate t r a ≤ t ∧
      baseRate t r a ≤ r-a := by
  have hl : baseRate t r a ≤ r-a := min_le_right _ _
  exact ⟨by linarith [h.gain,h.small,h.nonneg],by linarith [h.cap,h.nonneg],
    min_le_left _ _,hl⟩

theorem Margins.cut_rows (h : Margins x t r a s f) :
    Up x (2*cut x (f-x.ε)) f ∧ Down x (cut x (f-x.ε)) (f-2*x.ε) := by
  obtain ⟨hu,hl⟩ := x.cut (f-x.ε) (by linarith [h.rich,x.ep])
  exact ⟨((x.cost (by decide : 2≤100)).mul hu).relax (by linarith),hl.relax (by linarith)⟩

theorem double_lower (h : Down x M u) : Down x (2*M) u := h.sub (by omega)

theorem floor_upper (x : Scale) (u : ℝ) : Up x (cut x u) u :=
  ⟨Nat.floor_le (rpow_nonneg x.pos.le u)⟩

theorem widen (hu : Up x M u) (h : u ≤ v) : M ≤ cut x v := Nat.le_floor (hu.relax h).val

end Turaudit.Rich
