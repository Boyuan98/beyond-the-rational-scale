module

public import Audit.FillDistinct

/-! An occurrence of one original test. Indices owned by the other tests and dummy assertions are not required to satisfy any constraints. Slots of different leaves are distinct by ownership. -/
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

def old (B : Wire.Family D t) (i : Fin n) (j : X) := B.var j=i ∧ j≠B.dummy i

def slot (t : Wire.Forest X E P L) (z : E × Bool) :=
  if z.2 then t.second z.1 else t.first z.1

def tip (f : E → Leaf W) (z : E × Bool) :=
  if z.2 then mate (f z.1) else right (f z.1)

theorem owned (B : Wire.Family D t) (z : E × Bool) :
    old B (B.leaf z.1) (slot t z) := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := B.leaf_vars z.1
  unfold slot
  split
  · exact ⟨h₂,h₄⟩
  · exact ⟨h₁,h₃⟩

structure Active (B : Wire.Family D t) (i : Fin n) (T : Tables s G q) (R : Finset W) (a : W)
    (u : X → W) (f : E → Leaf W) (y : P → W) (r : L → W) : Prop where
  vars : Set.InjOn u {j | old B i j}
  leaf : ∀ e, B.leaf e=i → f e∈leaves T R a
  places : ∀ z, B.leaf z.1=i → u (slot t z)=tip f z
  firsts : Set.InjOn (first ∘ f) {e | B.leaf e=i}
  colours : Set.InjOn (colour T ∘ f) {e | B.leaf e=i}
  points : Set.InjOn y {j | B.point j=i}
  lines : Set.InjOn r {j | B.line j=i}
  off : ∀ j, B.line j=i → ∀ d, T.frame d ≠ r j
  outside : ∀ j, B.point j=i → LeafSupply.outside T (y j)
  clear : ∀ e, B.leaf e=i → ∀ j, B.line j=i →
    main T (f e) ≠ r j ∧ extra T (f e) ≠ r j
  root : ∀ e, B.leaf e=i → ∀ j, t.root e=some j → G.Adj (y j) (main T (f e))
  parent : ∀ j, B.point j=i → ∀ l, t.parent j=some l → G.Adj (y j) (r l)

def Labels (p : Plan (Routing.comp T K N) N) (B : Wire.Family D t) (i : Fin n) (x : X → ↥p.W) :=
  ∀ c, D.test c=i → c≠B.extra i →
    p.f (D.kind c) (x (D.arg c 0),x (D.arg c 1)) =
    p.f (D.kind c) (x (D.arg c 2),x (D.arg c 3))

theorem record {v : X → ↥p.W}
    (h : Labels p B i x) (hv : ∀ j, old B i j → v j=x j) : Recorded p D i v := by
  intro c hc
  by_cases hh : c=B.extra i
  · subst c
    simp only [B.extra_arg]
  have h₁ : ∀ d, v (D.arg c d)=x (D.arg c d) := by
    intro d
    apply hv
    subst i
    exact ⟨B.var_test _ _,B.old_arg c d hh⟩
  simp only [h₁]
  exact h c hc hh

end Turaudit.ForestFill
