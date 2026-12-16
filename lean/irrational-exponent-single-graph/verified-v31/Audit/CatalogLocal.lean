module

public import Audit.CatalogActive

/-! An arbitrary canonical test with a labelled scene must be feasible, since otherwise it occurs at the corresponding index of the complete catalogue of failures. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Catalog
open SimpleGraph Finset PG Module Selector
open scoped Classical
open Boards LeafSupply ForestFill
variable {A X E P L : Type} {n m : ℕ}
variable {u : Script A X E P L} {M : Model} {C : Set Model}
variable {F : Sheet n m} {i : Fin n}
variable {W : Type} [Fintype W] {G : SimpleGraph W} {q K : ℕ} {s : UnitScale} {T : Tables s G q}
    {N h : ℝ} {R Y Z : Finset W} {a : W} {v : X → W} {f : E → Leaf W}
    {y : P → W} {l : L → W}
    {p : Routing.Plan (Routing.comp T K N) N} {V : Finset (↥p.W)} {x : X → ↥p.W}

theorem labels {z : Xs (F i) → ↥p.W} {z' : Names F → ↥p.W}
    (hz : ∀ j, z' (name F i j)=z j) (he : agree p.f (F i).2 z) :
    Labels p (family F) i z' := by
  rintro ⟨k,j⟩ h hn
  change k=i at h
  subst k
  cases j with
  | none => exact (hn rfl).elim
  | some j =>
    have hv : ∀ d, z' ((claims F).arg ⟨i,some j⟩ d)=z ((F i).2.arg j d) :=
      fun d => hz _
    simp only [hv]
    exact he j

theorem unlisted (h : ForestFill.Local (family F) p V a) (z₀ : ↥p.W) (i : Fin n) :
    ¬ Occurs (F i).2 p V a := by
  rintro ⟨z,g,b,c,hs,he⟩
  obtain ⟨z',hz⟩ := continue_at (name_inj F i) z z₀
  obtain ⟨g',hg⟩ := continue_at (leaf_inj F i) g ((a,a),(a,a))
  obtain ⟨b',hb⟩ := continue_at (point_inj F i) b a
  obtain ⟨c',hc⟩ := continue_at (line_inj F i) c a
  exact h i z' g' b' c' (active hs (fun j => congrArg (Plant.point p) (hz j)) hg hb hc)
    (labels hz he)

theorem populated (p : Routing.Plan (Routing.comp T K N) N) (hn : Routing.Large N) :
    Nonempty (↥p.W) := by
  have h : 0<(p.W.card:ℝ) :=
    (show 0<Routing.finalSize N from Real.rpow_pos_of_pos hn.pos _).trans_le p.big
  exact (card_pos.mp (by exact_mod_cast h : 0<p.W.card)).coe_sort

theorem valid {t : Test m} (h : ForestFill.Local (book C m) p V a) (hn : Routing.Large N)
    (ht : Occurs t.2 p V a) : Pass C t.2 := by
  by_contra hh
  obtain ⟨i,hv⟩ := contains (t:=t) hh
  have hu := unlisted h (Classical.choice (populated p hn)) i
  rw [hv] at hu
  exact hu ht

end Turaudit.Catalog
