module

public import Audit.Roster

/-! Reading a replacement from just its two private positions,
the shared colour vertices and the new vertices of this path.
No other positions enter these conditions. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Wire
open Selector Finset
open scoped Classical
variable {n : ℕ} {A X E P L Q M : Type*}
  (D : Specs n A X) (t : Forest X E P L) {J : Q → M → Prop}
  (U : Table J) (k : Stable n A X E → Q)

def assignment (c : Pos n A X → Bool → Q) (g : Use n A X → Piece → Q) :
    Index n A X E → Q :=
  Sum.elim k (Sum.elim (Function.uncurry c) (Function.uncurry g)) ∘ role

def localMap (u : Use n A X) (x y : Bool → Q) (z : Piece → Q) : Index n A X E → Q :=
  assignment k (fun p => if p=source D u then x else y) (fun _ => z)

def ready (u : Use n A X) (x y : Bool → Q) (z : Piece → Q) :=
  (∀ j f, takes D (part (E:=E) u j) f → J (z j) (U.fr f)) ∧
  (∀ i b, map3 (localMap D k u x y z) (triple D t (.coord u i b)) ∈ U.tab) ∧
  ∀ i j, map3 (localMap D k u x y z) (triple D t (.step u i j)) ∈ U.tab

variable (c : Pos n A X → Bool → Q) (g : Use n A X → Piece → Q)
  (u : Use n A X)

theorem assigned_stable (s : Stable n A X E) : assignment k c g (stable s) = k s := by
  rw [assignment,Function.comp_apply,role_stable]
  rfl

theorem assigned_part (z : Piece) : assignment k c g (part u z) = g u z := by
  rw [assignment,Function.comp_apply,role_part]
  rfl

theorem local_state (i : Fin 1000) (b : Bool) :
    localMap D k u (c (source D u)) (c (target D u)) (g u) (state D u i b) =
      assignment k c g (state D u i b) := by
  unfold state
  split
  · cases b <;> simp [atEnd,localMap,assignment,role,Function.uncurry,(distinct_uses D u).symm]
  split
  · cases b <;> simp [atEnd,localMap,assignment,role,Function.uncurry,(distinct_uses D u).symm]
  rfl

theorem local_coord (i : Fin 999) (b : Bool) :
    map3 (localMap D k u (c (source D u)) (c (target D u)) (g u)) (triple D t (.coord u i b)) =
    map3 (assignment k c g) (triple D t (.coord u i b)) := by
  simp only [map3,triple,left,direction]
  split <;> rw [local_state,local_state] <;> rfl

theorem local_step (i : Fin 999) (j : Fin 4) :
    map3 (localMap D k u (c (source D u)) (c (target D u)) (g u)) (triple D t (.step u i j)) =
    map3 (assignment k c g) (triple D t (.step u i j)) := rfl

def leafImage (e : E) (b : Bool) : Triple Q :=
  if b then (k .anchor,k (.right (.inl (.var (t.second e)))),k (.leaf e true))
  else (k (.leaf e false),k (.right (.inl (.var (t.first e)))),k (.leaf e true))

theorem assigned_leaf (e : E) (b : Bool) :
    map3 (assignment k c g) (triple D t (.leaf e b)) = leafImage t k e b := by
  cases b <;> rfl

theorem assigned_explicit (p : Base n A X) :
    map3 (assignment k c g) (triple D t (.explicit p)) =
      (c (expose p) false,k (.right p),c (expose p) true) := rfl

end Turaudit.Wire
