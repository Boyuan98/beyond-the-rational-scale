module

public import Audit.PlantFrame

/-! Separate the actual placement of the tree forest from the global wiring. This interface mentions no chain, probabilistic event, seed assignment, or copy of the forbidden graph. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Plant
open Selector Finset Transport Boards Routing Wire SimpleGraph
open scoped Classical
variable {W A X J P L : Type*} {n : ℕ}
    {D : Specs n A X} {t : Wire.Forest X J P L}
    {k : Stable n A X J → W} {a : Option J → W} {b : X ⊕ Option Bool → W} {c : J → W}
    {y : P → W} {r : L → W}
variable [Fintype W] {G : SimpleGraph W} {q K : ℕ} {s : UnitScale}
    {T : Tables s G q} {N b₀ : ℝ}
variable {v : X → W}

def observation (t : Wire.Forest X J P L) (v : X → W) (a : Option J → W) (c : J → W)
    (e : J) (i : Bool) : Wire.Triple W :=
  if i then (a none,v (t.second e),c e) else (a (some e),v (t.first e),c e)

structure Grove (T : Tables s G q) (t : Wire.Forest X J P L)
    (v : X → W) (a : Option J → W) (c : J → W) (y : P → W) (r : L → W) : Prop where
  first : Function.Injective a
  colour : Function.Injective c
  ax : ∀ i, a i ∈ T.indices .A
  cx : ∀ i, c i ∈ T.indices .C
  sites : ∀ e d, observation t v a c e d ∈ T.physical.tab
  points : Function.Injective y
  lines : Function.Injective r
  off : ∀ f j, T.frame f ≠ r j
  outside : ∀ p f, ¬G.Adj (y p) (T.frame f)
  clear : ∀ e d j, T.physical.line (observation t v a c e d) ≠ r j
  root : ∀ e p, t.root e=some p → G.Adj (y p) (T.physical.line (observation t v a c e false))
  parent : ∀ p j, t.parent p=some j → G.Adj (y p) (r j)

theorem early_leaf (hb : ∀ x, b (.inl x)=v x) (n : ℕ) (A : Type*) (T : Tables s G q)
    (e : J) (d : Bool) : leafImage t (assigned n A T a b c) e d = observation t v a c e d := by
  cases d <;> simp [leafImage,assigned,observation,hb]

theorem Grove.seed (h : Grove T t v a c y r) (hn : 0<n) (D : Specs n A X)
    (hb : ∀ x, b (.inl x)=v x) (hi : Function.Injective b) (hr : ∀ i, b i∈T.indices .B) :
    Seed D t T.physical (assigned n A T a b c) y r := by
  have hd : Distinct T a b c := ⟨h.first,hi,h.colour,h.ax,hr,h.cx⟩
  refine ⟨hd.index hn A,h.points,h.lines,hd.apart hn D h.outside,h.off,hd.frame hn D,?_,?_,?_,h.parent⟩
  · intro e d
    rw [early_leaf hb]
    exact h.sites e d
  · intro e d j
    rw [early_leaf hb]
    exact h.clear e d j
  · intro e p he
    rw [early_leaf hb]
    exact h.root e p he

end Turaudit.Plant
