module

public import Audit.RichAvailable
public import Audit.RichUnavailable

/-! Uniform over the two homogeneous types, with a strictly positive power saving. No quantifier ties the support or the rows to an earlier choice of bases. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Rich
open Finset SimpleGraph Cubic Rect Real
open scoped Classical
variable {W X Y : Type*} [Fintype W] [Fintype X] [Fintype Y] {I : X → Y → Prop}
    {G : SimpleGraph W} {T : Finset (Tri W)} {L : W × W → Finset W} {z : W}
    {P d p n m K : ℕ} {hn : R0.Legal n} {x : Scale} {a r s f t : ℝ}

def kind (hn : R0.Legal n) (G : SimpleGraph W) (K : ℕ) (z : W) (b : Bool) (u : Tri W) :=
  if b then Glue.Available (Glue.small hn) G K (vec u) else Root hn G K z u

theorem sparse (e : Glue.Edge I) (hf : (Glue.final (Glue.triple (Glue.small hn)) I).Free G)
    (hm : Margins x t r a s f) (hs : Setup x n (4*Glue.avoidSize (Glue.small hn) I) m)
    (h : Groups T P d) (hP : Up x P (t+x.ε)) (hd : Up x d (r-a+x.ε))
    (hc : Supply G L T (cut x f) p) (hp : Up x p (s+x.ε))
    (b : Bool) (ha : ∀ u ∈ T, kind hn G (4*Glue.avoidSize (Glue.small hn) I) z b u) :
    Up x T.card (wanted t r a-x.ε) := by
  rcases x.alternative T.card (wanted t r a-x.ε) with ht|ht
  · obtain ⟨U,A,D,hu,hg⟩ := trim hm h hP hd ht
    have hl : Supply G L U (2*cut x (f-x.ε)) p :=
      ⟨(hc.sub hu).bound,(hc.sub hu).adj,fun u hh =>
        (widen hm.cut_rows.1 le_rfl).trans (hc.rich u (hu hh))⟩
    exfalso
    cases b
    · exact abundant_root (z:=z) hm hs hg hl hp (fun u hh => ha _ (hu hh))
    · exact abundant e hf hm hs hg hl hp (fun u hh => ha _ (hu hh))
  · exact ht

end Turaudit.Rich
