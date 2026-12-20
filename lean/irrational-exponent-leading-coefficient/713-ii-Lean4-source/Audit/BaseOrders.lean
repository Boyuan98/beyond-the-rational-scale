module

public import Audit.BaseBudget

/-! Simultaneous requirements are imposed on complete triples of incidences. Permutations move the points and their base lines together. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Subcritical
open Finset SimpleGraph Rect Cubic CycleGroup Filter PowScale
open scoped Classical
open Turaudit.Small
variable {Ω W : Type*} [Fintype Ω] {n K R U p : ℕ} {hn : R0.Legal n}
    {G : SimpleGraph W} {x y : Ω → W} {A X : Finset W}
section basic
omit [Fintype Ω]
variable {τ : Slot → Slot} {u v : Tri Ω}

def turn3 (τ : Slot → Slot) (u : Tri Ω) : Tri Ω :=
  (Rich.atRole u (τ (some false)),Rich.atRole u (τ (some true)),Rich.atRole u (τ none))

theorem at_turn (a : Slot) (u : Tri Ω) (τ : Slot → Slot) :
    Rich.atRole (turn3 τ u) a = Rich.atRole u (τ a) := by rcases a with _|(_|_) <;> rfl

theorem turn_id (u : Tri Ω) : turn3 id u = u := rfl

theorem turn_inj (ht : Function.Injective τ) : Function.Injective (turn3 τ : Tri Ω → Tri Ω) := by
  intro u v he
  have hx : ∀ i, Rich.atRole u i=Rich.atRole v i := by
    intro i
    obtain ⟨k,rfl⟩ := Finite.injective_iff_surjective.mp ht i
    rw [← at_turn k,← at_turn k,he]
  exact Prod.ext (hx (some false)) (Prod.ext (hx (some true)) (hx none))

theorem at_points (x : Ω → W) (u : Tri Ω) (a : Slot) :
    Rich.atRole (Pick.rowTriple x u) a=x (Rich.atRole u a) := by
  rcases a with _|(_|_) <;> rfl

def proper (hn : R0.Legal n) (G : SimpleGraph W) (K : ℕ) (x y : Ω → W) (u : Tri Ω) :=
  ¬Glue.Available (Glue.small hn) G K (vec (Pick.rowTriple x u)) ∧
    Pick.clean x y (block hn G K) u

end basic

variable {u : Tri Ω}
def ordersFor (all : Bool) : Finset (Slot → Slot) := if all then orders else {id}

theorem identity (all : Bool) : id ∈ ordersFor all := by
  cases all
  · simp [ordersFor]
  · exact mem_orders.mpr Function.injective_id

def samples (hn : R0.Legal n) (G : SimpleGraph W) (K : ℕ) (x y : Ω → W) (all : Bool) :=
  (univ : Finset (Tri Ω)).filter fun u => ∀ τ ∈ ordersFor all, proper hn G K x y (turn3 τ u)

theorem at_sample {all : Bool} : u ∈ samples hn G K x y all ↔
    ∀ τ ∈ ordersFor all, proper hn G K x y (turn3 τ u) := by simp [samples]

end Turaudit.Subcritical
