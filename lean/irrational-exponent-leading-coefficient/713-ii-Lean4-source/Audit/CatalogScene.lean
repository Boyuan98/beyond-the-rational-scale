module

public import Audit.CatalogExclude

/-! Local occurrence in an ordinary host. A scene only contains the vertices of the one test named here. Assignments elsewhere are default values and never invoked for an old variable or tree. -/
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

structure Scene (u : Script A X E P L) (T : Tables s G q) (R : Finset W) (a : W)
    (v : X → W) (f : E → Leaf W) (y : P → W) (l : L → W) : Prop where
  vars : Function.Injective v
  leaf : ∀ e, f e∈leaves T R a
  places : ∀ z, v (slot u.tree z)=tip f z
  firsts : Function.Injective (first ∘ f)
  colours : Function.Injective (colour T ∘ f)
  points : Function.Injective y
  lines : Function.Injective l
  off : ∀ j d, T.frame d ≠ l j
  outside : ∀ j, LeafSupply.outside T (y j)
  clear : ∀ e j, main T (f e)≠l j ∧ extra T (f e)≠l j
  root : ∀ e j, u.tree.root e=some j → G.Adj (y j) (main T (f e))
  parent : ∀ j b, u.tree.parent j=some b → G.Adj (y j) (l b)

def agree {Q B : Type} (lab : Bool → Q × Q → B) (u : Script A X E P L) (x : X → Q) :=
  ∀ j, lab (u.kind j) (x (u.arg j 0),x (u.arg j 1)) =
       lab (u.kind j) (x (u.arg j 2),x (u.arg j 3))

def Occurs (u : Script A X E P L) (p : Routing.Plan (Routing.comp T K N) N)
    (V : Finset (↥p.W)) (a : W) :=
  ∃ (x : X → ↥p.W) (f : E → Leaf W) (y : P → W) (l : L → W),
    Scene u T (raw p V) a (Plant.point p ∘ x) f y l ∧ agree p.f u x

theorem continue_at {I J Q : Type} {b : I → J} (hi : Function.Injective b)
    (f : I → Q) (z : Q) : ∃ g : J → Q, ∀ i, g (b i)=f i := by
  let g := fun j => if h : ∃ i, b i=j then f (Classical.choose h) else z
  refine ⟨g,?_⟩
  intro i
  have h : ∃ i', b i'=b i := ⟨i,rfl⟩
  unfold g
  rw [dite_eq_left h,hi (Classical.choose_spec h)]

theorem old_name {j : Names F} (h : old (family F) i j) : ∃ x, name F i x=j := by
  rcases j with ⟨k,_|x⟩
  · obtain ⟨he,hn⟩ := h
    change k=i at he
    subst k
    exact (hn rfl).elim
  · have he : k=i := h.1
    subst k
    exact ⟨x,rfl⟩

theorem old_leaf {e : Leaves F} (h : (family F).leaf e=i) : ∃ j, leaf F i j=e := by
  rcases e with ⟨k,j⟩
  change k=i at h
  subst k
  exact ⟨j,rfl⟩

theorem old_point {e : Points F} (h : (family F).point e=i) : ∃ j, point F i j=e := by
  rcases e with ⟨k,j⟩
  change k=i at h
  subst k
  exact ⟨j,rfl⟩

theorem old_line {e : Lines F} (h : (family F).line e=i) : ∃ j, line F i j=e := by
  rcases e with ⟨k,j⟩
  change k=i at h
  subst k
  exact ⟨j,rfl⟩

end Turaudit.Catalog
