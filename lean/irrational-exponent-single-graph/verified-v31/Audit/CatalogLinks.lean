module

public import Audit.CatalogRoles

/-! Both observation lines, their three displayed points, and the two root edges are carried to the required incidences. Forget the added assertion only after reading the active test. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Catalog
open SimpleGraph Finset PG Module Selector
open scoped Classical
variable {A X E P L : Type} {n m : ℕ}
variable {u : Script A X E P L} {M : Model} {C : Set Model}
variable (F : Sheet n m) (i : Fin n)

theorem leaf_kept {x : Dots (F i)} {e : Es (F i)} {b : Bool}
    (h : needs (F i).2 x (.leaf e b)) :
    Wire.incidence (claims F) (trees F) (dots F i x) (bars F i (.leaf e b)) := by
  cases b <;> cases x <;>
    simp [needs,Wire.member,endpoints,Wire.incidence,Wire.triple,trees,
      dots,bars,name,leaf,point] at h ⊢
  all_goals simp_all

theorem line_kept {x : Dots (F i)} {l : Ls (F i)} (h : needs (F i).2 x (.root l)) :
    Wire.incidence (claims F) (trees F) (dots F i x) (bars F i (.root l)) := by
  cases x <;> simp [needs] at h
  simp [Wire.incidence,dots,bars,point,line,trees,h]

theorem kept (x : Dots (F i)) (l : Bars (F i)) (h : needs (F i).2 x l) :
    Wire.incidence (claims F) (trees F) (dots F i x) (bars F i l) := by
  cases l with
  | frame f => exact frame_kept F i h
  | leaf e b => exact leaf_kept F i h
  | root l => exact line_kept F i h

theorem read (M : Model) (h : Wire.Feasible (family F) (onLine M.r) M.r i) :
    Nonempty (Diagram M (F i).2) := by
  obtain ⟨p,l,S,hp,hl,hh,hv,hd,ha,hb,hc,he⟩ := h
  refine ⟨p ∘ dots F i,l ∘ bars F i,S,?_,?_,?_,hv,hd,ha,hb,hc,?_⟩
  · exact fun x y e => dots_inj F i (hp (dot_kept F i x) (dot_kept F i y) e)
  · exact fun x y e => bars_inj F i (hl (bar_kept F i x) (bar_kept F i y) e)
  · exact fun x j e => hh _ (dot_kept F i x) _ (bar_kept F i j) (kept F i _ _ e)
  · intro j
    exact (he ⟨i,some j⟩ rfl (by simp [family])).2

end Turaudit.Catalog
