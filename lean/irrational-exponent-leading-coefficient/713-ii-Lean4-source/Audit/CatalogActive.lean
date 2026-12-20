module

public import Audit.CatalogScene

/-! Transport all incidences and injectivity constraints into the active component. Parent maps are checked before any filling is performed. -/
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
variable {z : Xs (F i) → W} {g : Es (F i) → Leaf W} {b : Ps (F i) → W} {c : Ls (F i) → W}
    {z' : Names F → W} {g' : Leaves F → Leaf W} {b' : Points F → W} {c' : Lines F → W}

theorem carried {I J Q : Type} {d : I → J} {s : J → Prop} {f : I → Q} {g : J → Q}
    (hs : ∀ {j}, s j → ∃ a, d a=j) (hi : Function.Injective f)
    (he : ∀ j, g (d j)=f j) : Set.InjOn g {j | s j} := by
  intro x hx y hy e
  obtain ⟨u,rfl⟩ := hs hx
  obtain ⟨v,rfl⟩ := hs hy
  rw [he,he] at e
  exact congrArg d (hi e)

theorem active (h : Scene (F i).2 T R a z g b c)
    (hz : ∀ j, z' (name F i j)=z j) (hg : ∀ e, g' (leaf F i e)=g e)
    (hb : ∀ j, b' (point F i j)=b j) (hc : ∀ l, c' (line F i l)=c l) :
    Active (family F) i T R a z' g' b' c' := by
  refine ⟨carried old_name h.vars hz,?_,?_,
    carried old_leaf h.firsts (fun j => congrArg first (hg j)),
    carried old_leaf h.colours (fun j => congrArg (colour T) (hg j)),
    carried old_point h.points hb,carried old_line h.lines hc,?_,?_,?_,?_,?_⟩
  · intro e he
    obtain ⟨j,rfl⟩ := old_leaf he
    rw [hg]
    exact h.leaf j
  · rintro ⟨e,d⟩ he
    obtain ⟨j,rfl⟩ := old_leaf (e:=e) he
    rw [slot_at,hz,h.places]
    cases d <;> simp [tip,hg]
  · intro l hl
    obtain ⟨j,rfl⟩ := old_line hl
    rw [hc]
    exact h.off j
  · intro j hj
    obtain ⟨k,rfl⟩ := old_point hj
    rw [hb]
    exact h.outside k
  · intro e he l hl
    obtain ⟨j,rfl⟩ := old_leaf he
    obtain ⟨k,rfl⟩ := old_line hl
    rw [hg,hc]
    exact h.clear j k
  · intro e he j hj
    obtain ⟨e',rfl⟩ := old_leaf he
    obtain ⟨j',hu,rfl⟩ := attach (Y:=fun i => Ps (F i)) (i:=i)
      (s:=(F i).2.tree.root e') hj
    change G.Adj (b' (point F i j')) (main T (g' (leaf F i e')))
    rw [hb,hg]
    exact h.root _ _ hu
  · intro j hj l hl
    obtain ⟨j',rfl⟩ := old_point hj
    obtain ⟨l',hu,rfl⟩ := attach (Y:=fun i => Ls (F i)) (i:=i)
      (s:=(F i).2.tree.parent j') hl
    change G.Adj (b' (point F i j')) (c' (line F i l'))
    rw [hb,hc]
    exact h.parent _ _ hu

end Turaudit.Catalog
