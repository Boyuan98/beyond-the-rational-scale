module

public import Audit.PlantPlace
public import Audit.WireShape

/-! The last stage is an injective embedding in an ordinary bipartite host. The tree data and one test's equalities suffice. The routes, individual success bounds, nonzero tests and three visible switch positions are no longer extra hypotheses on the placement. -/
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
variable {p : Plan (Routing.comp T K N) N} {x : X → ↥p.W}
variable [Fintype A] [Fintype X] [Fintype J] [Fintype P] [Fintype L] {i : Fin n}

def allowance (n : ℕ) (A X J P L : Type*) [Fintype A] [Fintype X] [Fintype J]
    [Fintype P] [Fintype L] := 10*Fintype.card (Vertices n A X J P L)+100

theorem copy (ht : Prepared D t T K N b₀)
    (hk : 2*Fintype.card (Vertices n A X J P L) ≤ K)
    (hs : (Fintype.card X:ℝ) < finalSize N)
    (h : Grove T t (point p ∘ x) a c y r) (hx : Function.Injective x) (he : Recorded p D i x) :
    H D t ⊑ Inc.graph G.Adj := by
  have hn : 0<n := Nat.zero_lt_of_lt i.isLt
  obtain ⟨z,hz⟩ := fresh_base x hs
  let : Nonempty W := ⟨T.P.v⟩
  have hg := place h hn D hx hz
  apply Wire.assemble hg ht.replaces hk ht.nonzero p.R i z x (recorded_known he)
  · exact as_base p z
  · rfl
  · simp only [assigned,Fin.val_last,ne_eq,show ¬n=0 from hn.ne',not_false_eq_true,decide_true]
    rfl
  · exact fun j => as_base p (x j)

theorem ordinary (ht : Prepared D t T K N b₀)
    (hk : 2*Fintype.card (Vertices n A X J P L) ≤ K)
    (hs : (Fintype.card X:ℝ) < finalSize N)
    (h : Grove T t (point p ∘ x) a c y r) (hx : Function.Injective x) (he : Recorded p D i x)
    (hr : Rooted t) (hg : G.IsBipartite) : H D t ⊑ G :=
  Inc.ordinary_copy (Wire.connected D t hr) hg (copy ht hk hs h hx he)

def Block (D : Specs n A X) (t : Wire.Forest X J P L) (p : Plan (Routing.comp T K N) N) :=
  ∀ (i : Fin n) (x : X → ↥p.W), Function.Injective x →
  ∀ (a : Option J → W) (c : J → W) (y : P → W) (r : L → W),
  Grove T t (point p ∘ x) a c y r → ¬Recorded p D i x

end Turaudit.Plant
