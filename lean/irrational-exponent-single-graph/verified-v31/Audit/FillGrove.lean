module

public import Audit.FillInj

/-! The two observations of every leaf occur in the table with the correct physical lines. This supplies the entire forest required for the graph embedding. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.ForestFill
open SimpleGraph Finset Transport Boards Routing Selector LeafSupply
open scoped Classical
variable {A X E P L W : Type*} {n : ℕ} {D : Specs n A X} {t : Wire.Forest X E P L}
    {B : Wire.Family D t} {i : Fin n} {f : E → Leaf W} {u : X → W} {y : P → W} {r : L → W}
variable [Fintype W] {G : SimpleGraph W} {q K : ℕ} {s : UnitScale} {T : Tables s G q}
    {N h : ℝ} {R Z Y M : Finset W} {a : W}
variable {p : Plan (Routing.comp T K N) N} {x : X → ↥p.W} {V : Finset (↥p.W)}
variable {v w : X → W} {r' : L → W} {y' : P → W} {g : E → Leaf W}

theorem start (hw : ∀ z, w (slot t z)=tip g z) (T : Tables s G q)
    (a : W) (e : E) :
    Plant.observation t w (lefts a g) (colour T ∘ g) e false=triple T (g e).1 := by
  change (first (g e), w (t.first e), colour T (g e))=_
  rw [show w (t.first e)=right (g e) from hw (e,false)]
  rfl

theorem endAt (hw : ∀ z, w (slot t z)=tip g z) (e : E) (he : g e∈leaves T R a) :
    Plant.observation t w (lefts a g) (colour T ∘ g) e true=triple T (g e).2 := by
  change (a,w (t.second e),colour T (g e))=_
  rw [show w (t.second e)=mate (g e) from hw (e,true),equal_colour he,← fixed he]
  rfl

theorem Patch.clear (hp : Patch B i T R a v y' r' f g) (hl : Lines B i T M f r')
    (e : E) (l : L) : main T (g e)≠r' l ∧ extra T (g e)≠r' l := by
  by_cases he : B.leaf e=i
  · rw [hp.keep e he]
    exact hl.clear e he l
  exact ⟨(hp.fresh e he).1.lines 4 l,(hp.fresh e he).1.lines 5 l⟩

theorem Patch.tree (hp : Patch B i T R a v y' r' f g)
    (ha : a∈T.indices .A) (hd : Active B i T R a u f y r)
    (hl : Lines B i T M f r') (hh : Points B i T Y y' r')
    (he : ∀ j, B.point j=i → y' j=y j) (hw : ∀ z, w (slot t z)=tip g z) :
    Plant.Grove T t w (lefts a g) (colour T ∘ g) y' r' := by
  refine ⟨hp.firsts hd,hp.inj_field 2 hd.colours,?_,fun e => in_colour (hp.site hd e),?_,
    hh.inj,hl.inj,fun d l => hl.off l d,hh.off,?_,?_,hh.parent⟩
  · rintro (_|e)
    · exact ha
    · exact in_first (hp.site hd e)
  · rintro e (_|_)
    · rw [start hw]
      exact in_tab (main_cell (hp.site hd e))
    · rw [endAt hw e (hp.site hd e)]
      exact in_tab (mate_cell (hp.site hd e))
  · rintro e (_|_) l
    · rw [start hw]
      exact (hp.clear hl e l).1
    · rw [endAt hw e (hp.site hd e)]
      exact (hp.clear hl e l).2
  · intro e j hj
    rw [start hw]
    by_cases h : B.leaf e=i
    · rw [hp.keep _ h,he _ ((B.leaf_owner _ _ hj).symm.trans h)]
      exact hd.root e h j hj
    exact (hp.fresh e h).1.root j hj

end Turaudit.ForestFill
