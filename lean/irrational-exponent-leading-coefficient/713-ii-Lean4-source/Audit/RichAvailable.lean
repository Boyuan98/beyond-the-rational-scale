module

public import Audit.RichTrim

/-! An explicit contradiction from the dependent-random-choice inequality. No asymptotic estimate for the number of unused pairs is needed. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Rich
open Finset SimpleGraph Cubic Rect Real
open scoped Classical
variable {W X Y : Type*} [Fintype X] [Fintype Y] {I : X → Y → Prop}
    {G : SimpleGraph W} {T : Finset (Tri W)} {L : W × W → Finset W}
    {A D p n m : ℕ} {hn : R0.Legal n} {x : Scale} {a r s f t : ℝ}

theorem abundant (e : Glue.Edge I) (hf : (Glue.final (Glue.triple (Glue.small hn)) I).Free G)
    (hm : Margins x t r a s f) (hs : Setup x n (4*Glue.avoidSize (Glue.small hn) I) m)
    (h : Trimmed x T A D (baseRate t r a) r a)
    (hc : Supply G L T (2*cut x (f-x.ε)) p) (hp : Up x p (s+x.ε))
    (ha : ∀ u ∈ T, Glue.Available (Glue.small hn) G (4*Glue.avoidSize (Glue.small hn) I) (vec u)) :
    False := by
  let b := Glue.avoidSize (Glue.small hn) I
  let u := baseRate t r a
  let z := 2*cut x (f-x.ε)
  have hb : Up x b x.ε := hs.block.sub (by unfold b; omega)
  have hz : Up x z f := hm.cut_rows.1
  have hz' : Down x z (f-2*x.ε) := double_lower hm.cut_rows.2
  have h₂ := x.cost (by decide : 2≤100)
  have hh : Up x (b*z+2*p) (s+3*x.ε) :=
    (hb.mul hz).sum (h₂.mul hp) (by linarith [x.ep,hm.small]) (by linarith)
  have hu : Up x ((A*D)^3*(b*z+2*p)+A^3*(2*b*D)^3*z) (3*u+3*(r-a)+s+16*x.ε) := by
    apply (((h.side.mul h.menu).pow 3).mul hh).sum
      (((h.side.pow 3).mul (((h₂.mul hb).mul h.menu).pow 3)).mul hz)
    · unfold u; push_cast; linarith [x.ep]
    · unfold u; push_cast; linarith [x.ep,hm.small]
  have he := available_bound e hf (avail_units hm hs).1 h.group h.small hc ha
  apply ((h.count.pow 3).mul hz').false_of (((h.side.pow 2).mul hu).sub he)
  unfold u wanted
  push_cast
  linarith [x.ep,hm.gain]

end Turaudit.Rich
