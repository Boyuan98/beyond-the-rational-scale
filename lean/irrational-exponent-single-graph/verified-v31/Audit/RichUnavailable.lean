module

public import Audit.RichTrim

/-! Choose the high-point threshold, block size, and minimum degree with slack for all floors. The blocking budget and length may vary with the host. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Rich
open Finset SimpleGraph Cubic Rect Real
open scoped Classical
variable {W X Y : Type*} [Fintype W] [Fintype X] [Fintype Y] {I : X → Y → Prop}
    {G : SimpleGraph W} {T : Finset (Tri W)} {L : W × W → Finset W} {z : W}
    {A D p n m : ℕ} {hn : R0.Legal n} {x : Scale} {a r s f t : ℝ}

theorem abundant_root (hm : Margins x t r a s f)
    (hs : Setup x n (4*Glue.avoidSize (Glue.small hn) I) m)
    (h : Trimmed x T A D (baseRate t r a) r a)
    (hc : Supply G L T (2*cut x (f-x.ε)) p) (hp : Up x p (s+x.ε))
    (ha : ∀ u ∈ T, Root hn G (4*Glue.avoidSize (Glue.small hn) I) z u) :
    False := by
  let u := baseRate t r a
  let j := u+r-2*a-10*x.ε
  let v := u-a+f-s-20*x.ε
  let l := u-2*a+f-s-40*x.ε
  have hj : x.ε≤j := by unfold j u; linarith [x.ep,hm.support.1,hm.row,hm.nonneg]
  have hv : x.ε≤v := by unfold v u; linarith [x.ep,hm.gain,hm.nonneg]
  have hl : x.ε≤l := by unfold l u; linarith [x.ep,hm.gain,hm.nonneg]
  obtain ⟨hJ,hJ'⟩ := x.cut j hj
  obtain ⟨hV,hV'⟩ := x.cut v hv
  obtain ⟨hL,hL'⟩ := x.cut l hl
  obtain ⟨hR,hR'⟩ := tuned x
  obtain ⟨_,hb,hq⟩ := avail_units hm hs
  have hw := hs.walk_at hV (by unfold v u; linarith [hm.support.2.1,hm.small,hm.nonneg,x.ep])
  apply forcing (k:=cut x l) h.group hc h.count.pos hJ'.pos hV'.pos _ _ hb hq ha _ _ hR'.pos _ hs.len hw
  · apply compare (((x.cost (by decide : 4≤100)).mul h.side).mul hJ) h.count
    unfold j u wanted
    linarith [x.ep]
  · apply compare ((hV.mul h.menu).mul hp) (hJ'.mul (double_lower hm.cut_rows.2))
    unfold j v u
    linarith [x.ep]
  · have hsmall : 320*4^(4*Glue.avoidSize (Glue.small hn) I+3) ≤
        640*4^(4*Glue.avoidSize (Glue.small hn) I+3) := Nat.mul_le_mul_right _ (by decide)
    apply compare ((((hs.colours.sub hsmall).mul (h.side.pow 2)).mul h.menu).mul hL) (h.count.mul hV')
    unfold l v u wanted
    push_cast
    linarith [x.ep]
  · apply compare (((hs.colours.mul (h.side.pow 2)).mul hV).mul hR) (h.count.mul hL')
    unfold l v u wanted
    push_cast
    linarith [hm.row,x.ep]
  · apply compare ((x.cost (by decide : 20≤100)).mul hR) hL'
    unfold l u
    linarith [hm.gain,hm.nonneg,x.ep]

end Turaudit.Rich
