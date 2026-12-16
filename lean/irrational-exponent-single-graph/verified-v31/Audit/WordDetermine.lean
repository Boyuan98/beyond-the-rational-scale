module

public import Audit.WordEdge

/-! At either end, any specified path position or any specified opposite coordinate determines the whole auxiliary edge, with the word held fixed. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Transport
open SimpleGraph Finset Boards Wire
open scoped Classical
variable {W : Type*} [Fintype W] {G : SimpleGraph W} {q K m : ℕ}
    {s : UnitScale} {T : Tables s G q} {i : Bool} {x y z a b : W}
variable {w : Spell W} {p r : Track W}
variable {e f : Arrow W} {S R : Finset (Arrow W)}

theorem Fits.determine (h : Fits T i w e) (g : Fits T i w f) {j : Bool}
    (hj : e.state j=f.state j) (hp : e.path=f.path) : e=f := by
  have hs : e.state=f.state := by
    cases j
    · funext d b
      cases d
      · exact congrFun hj b
      rw [← h.value,← g.value,hp,hj]
    · have hl (b : Bool) := h.step b
      have he (b : Bool) := h.value b
      rw [hp] at hl
      rw [hp,hj] at he
      funext d b
      cases d
      · exact (T.book false).row (hl b) (g.step b) ((he b).trans (g.value b).symm)
      · exact congrFun hj b
  cases e
  cases f
  simp only [Arrow.mk.injEq]
  exact ⟨hp,hs⟩

theorem Fits.by_label (h : Fits T i w e) (g : Fits T i w f) {j : Bool}
    (hj : e.state j=f.state j) {k : Fin 5} (hk : e.path k=f.path k) : e=f :=
  h.determine g hj (h.read.unique g.read hk)

theorem Fits.by_tag (h : Fits T i w e) (g : Fits T i w f) {j b : Bool}
    (hj : e.state j=f.state j) (hb : e.state (!j) b=f.state (!j) b) : e=f := by
  have hh : e.state false b=f.state false b ∧ e.state true b=f.state true b := by
    cases j
    · exact ⟨congrFun hj b,hb⟩
    · exact ⟨hb,congrFun hj b⟩
  have ha := h.step b
  have he := h.value b
  rw [hh.1] at ha
  rw [hh.1,hh.2] at he
  exact h.by_label g hj ((T.book false).col ha (g.step b) (he.trans (g.value b).symm))

end Turaudit.Transport
