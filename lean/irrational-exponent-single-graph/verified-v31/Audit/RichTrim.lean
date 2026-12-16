module

public import Audit.RichMargins

/-! An averaging step with all floors and constants included. It applies separately to each of the two homogeneous families. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Rich
open Finset SimpleGraph Cubic Rect Real
open scoped Classical
variable {W : Type*} {T : Finset (Tri W)} {P d : ℕ} {x : Scale} {a r s f t : ℝ}

structure Trimmed (x : Scale) (T : Finset (Tri W)) (A D : ℕ) (u r a : ℝ) : Prop where
  group : Groups T A D
  small : A≤D
  side : Up x A (u+x.ε)
  menu : Up x D (r-a+2*x.ε)
  count : Down x T.card (wanted u r a-6*x.ε)

theorem trim (hm : Margins x t r a s f) (h : Groups T P d)
    (hp : Up x P (t+x.ε)) (hd : Up x d (r-a+x.ε))
    (ht : Down x T.card (wanted t r a-x.ε)) :
    ∃ (U : Finset (Tri W)) (A D : ℕ), U ⊆ T ∧ Trimmed x U A D (baseRate t r a) r a := by
  obtain ⟨h₀,_,ht',hr⟩ := hm.support
  let B := cut x (t+2*x.ε)
  let D := cut x (r-a+2*x.ε)
  let A := cut x (baseRate t r a+x.ε)
  have hB : Up x B (t+2*x.ε) := floor_upper _ _
  have hD : Up x D (r-a+2*x.ε) := floor_upper _ _
  have hA : Up x A (baseRate t r a+x.ε) := floor_upper _ _
  have hA' : Down x A (baseRate t r a) :=
    (x.cut (baseRate t r a+x.ε) (by linarith [x.ep])).2.relax (by linarith)
  have hb : Groups T B D :=
    ⟨fun b => (h.size b).trans (widen hp (by linarith [x.ep])),
      fun b y => (h.choices b y).trans (widen hd (by linarith [x.ep]))⟩
  obtain ⟨U,hu,hg,hc⟩ := thin hb (widen hA (by linarith [x.ep])) hA'.pos
  refine ⟨U,A,D,hu,hg,widen hA (by linarith [x.ep]),hA,hD,?_⟩
  apply (ht.mul (hA'.pow 2)).div hc ((x.cost (by decide : 4≤100)).mul (hB.pow 2))
  unfold wanted
  push_cast
  linarith

variable {X Y : Type*} [Fintype X] [Fintype Y] {I : X → Y → Prop} {n m : ℕ}
    {hn : R0.Legal n}

theorem avail_units (hm : Margins x t r a s f)
    (hs : Setup x n (4*Glue.avoidSize (Glue.small hn) I) m) :
    2*Glue.avoidSize (Glue.small hn) I ≤ 2*cut x (f-x.ε) ∧
    4*Glue.avoidSize (Glue.small hn) I+2 ≤ cut x (f-x.ε) ∧
    demand n (4*Glue.avoidSize (Glue.small hn) I) ≤ 2*cut x (f-x.ε) := by
  have h₁ := compare hs.block hm.cut_rows.2 (by linarith [x.ep,hm.rich])
  have h₂ := compare hs.demand hm.cut_rows.2 (by linarith [x.ep,hm.rich])
  omega

end Turaudit.Rich
