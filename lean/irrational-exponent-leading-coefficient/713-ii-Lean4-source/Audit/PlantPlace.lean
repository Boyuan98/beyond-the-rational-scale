module

public import Audit.PlantSwitch

/-! Install planted trees, the visible variables and the three switch entries in the real host. Every later placement is delegated to the already verified wiring procedure. -/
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

def point (p : Plan (Routing.comp T K N) N) (x : ↥p.W) : W := x.val.val

theorem point_inj (p : Plan (Routing.comp T K N) N) : Function.Injective (point p) :=
  Subtype.val_injective.comp Subtype.val_injective

def enter (p : Plan (Routing.comp T K N) N) (x : X → ↥p.W) (z : ↥p.W) :=
  fun i => (values p x z i).val

theorem enter_inj {z : ↥p.W} (hx : Function.Injective x) (hz : ∀ j, x j≠z) :
    Function.Injective (enter p x z) :=
  Subtype.val_injective.comp (values_inj hx hz)

theorem start_index (z : Values T K N) : z.val ∈ T.indices .B :=
  Tables.right (T.inside (sub_starts z.property))

theorem place (h : Grove T t (point p ∘ x) a c y r) (hn : 0<n) (D : Specs n A X)
    {z : ↥p.W} (hx : Function.Injective x) (hz : ∀ j, x j≠z) :
    Seed D t T.physical (assigned n A T a (enter p x z) c) y r :=
  h.seed hn D (fun _ => rfl) (enter_inj hx hz) (fun i => start_index (values p x z i))

theorem as_base (p : Plan (Routing.comp T K N) N) (z : ↥p.W) :
    point p z = (alphabet T K N (starts T K N)).val (p.R.base z) := by
  rw [p.proper.base]
  rfl

end Turaudit.Plant
