module

public import Audit.CleanProp

/-! At threshold two any light pair on a line determines the line uniquely. State the numerical upper reduction directly with that threshold. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Mass
open SimpleGraph Finset Glue Filter Real Core
open scoped Classical
universe u v
variable {P : Type u} {L : Type v} [Fintype P] [Fintype L] {a k : ℕ}
    {I : P → L → Prop}

theorem from_draw {U V : Type*} [Fintype U] [Fintype V] (B : Block U V)
    (hk : 10^40<k) (e : Edge I) (hc : (Inc.graph I).Connected)
    {R : Relation} (hcount : Counting k R) (hp : Plane (numbered (Inc.graph I)) k 2 R)
    (h : ∀ᶠ n in atTop, Draw (final (triple B) I) (numbered (Inc.graph I)) k 2 n) :
    UpperGoal I B k :=
  upper_of_inputs hk (shape_numbered (final_shape (triple B) I hc e)) hcount hp
    (draw_cleaning h)

theorem Law.upper_two (law : Law.{u,v} k) (hk : 10^40<k) (ha : R0.Legal a)
    (hl : a+1=2*k) (e : Edge I) (hc : (Inc.graph I).Connected)
    {R : Relation} (hcount : Counting k R) (hp : Plane (numbered (Inc.graph I)) k 2 R) :
    UpperGoal I (small ha) k :=
  from_draw (small ha) hk e hc hcount hp (law.draw hk ha hl e (le_refl 2))

end Turaudit.Mass
