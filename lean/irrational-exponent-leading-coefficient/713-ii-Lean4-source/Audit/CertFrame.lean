module

public import Audit.CertGuard

/-! Every leaf and point in a simultaneous test uses a single change of coordinates. The root indices of distinct leaves remain distinct as line indices, even when their point root is shared. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Certificate
open Finset Compare Symbols ForestFill Vectors Matrix
open scoped Classical
open SimpleGraph Boards LeafSupply Catalog
variable {W : Type} [Fintype W] {G : SimpleGraph W} {q K : ℕ} {s : UnitScale} {T : Tables s G q}
    {N h : ℝ} {a : W} {C : Set Model} {m n : ℕ}
    {p : Routing.Plan (Routing.comp T K N) N} {V : Finset (↥p.W)}
variable {r : Region C m p h V}
variable {I P L : Type}
variable {d : Plot r I P L}
variable [Fintype I] (d : Plot r I P L) (S : Finset (Atom (↥p.W)))
variable {M : Model} (u : Diagram M (d.script S)) (hu : d.check (Compare.read u))

def Plot.frame :=
  camera u ((Compare.read u).X (base r.D).2.val) (diff (Compare.read u) (base r.D)) hu.1

theorem Plot.read_left (e : I × Bool) :
    (Compare.read u).X (array d.z e).b.val=u.value ((d.script S).tree.first e) :=
  read_name u (d.idx S (e,false))

theorem Plot.read_right (e : I × Bool) :
    (Compare.read u).X (array d.z e).c.val=u.value ((d.script S).tree.second e) :=
  read_name u (d.idx S (e,true))

theorem Plot.arm_image (e : I × Bool) :
    Rel (via (val r.D (Compare.read u)) (array d.z e).vec)
      (covector (d.frame S u hu) (u.l (.leaf e false))) := by
  have he : (array d.z e).check (Compare.read u) := (hu.2 e.1).1 e.2
  unfold Twig.check at he
  rw [he,d.read_left,d.read_right]
  exact leaf_line u _ _ _ e

theorem Plot.root_inc (i : I) (a : Bool) :
    u.l (.leaf (i,a) false) (u.p (.root (d.root i)))=0 :=
  u.inc _ _ (show needs (d.script S) (.root (d.root i)) (.leaf (i,a) false) from rfl)

theorem Plot.image (i : I) :
    Rel (via (val r.D (Compare.read u)) (d.z i).vec)
      (d.frame S u hu (u.p (.root (d.root i)))) := by
  rw [(hu.2 i).2]
  have hn : u.ln (.leaf (i,false) false)≠u.ln (.leaf (i,true) false) := by
    intro he
    have := u.li he
    simp at this
  refine (Vectors.lines M.r (d.frame S u hu)).merge hn
    (d.arm_image S u hu (i,false)) (d.arm_image S u hu (i,true))
    ((Vectors.points M.r (d.frame S u hu)).1 (u.pt (.root (d.root i)))) ?_ ?_
  · exact (covector_eval (d.frame S u hu) _ _).trans (d.root_inc S u i false)
  · exact (covector_eval (d.frame S u hu) _ _).trans (d.root_inc S u i true)

end Turaudit.Certificate
