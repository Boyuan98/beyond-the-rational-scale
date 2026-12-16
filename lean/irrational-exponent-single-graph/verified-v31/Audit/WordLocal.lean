module

public import Audit.WordLimit

/-! Identify the two source and target private positions with the omitted endpoints. The first and last indices and both parity conventions match the actual single graph. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Transport
open SimpleGraph Finset Boards Wire Selector
open scoped Classical
variable {W : Type*} [Fintype W] {G : SimpleGraph W} {q K m : ℕ}
    {s : UnitScale} {T : Tables s G q} {i : Bool} {x y z a b : W}
variable {w : Spell W} {p r : Track W}
variable {e f : Arrow W} {S R : Finset (Arrow W)}
variable {N b₀ ρ : ℝ}
variable {F : Arrow W → Finset W} {c : W → Fin 3}
variable {E : Time → Arrow W}
variable {A X J P L : Type*} {n : ℕ} (D : Specs n A X) (t : Forest X J P L)
    (k : Stable n A X J → W) (u : Use n A X)

def coord (a : Bool → Node W) (b : Bool) : Bool → W := fun d => a d b

def mapAt (E : Time → Arrow W) :=
  localMap D k u (coord (E 999).state false) (coord (E 999).state true) (fill E)

omit [Fintype W] in
theorem Circuit.state_at (h : Circuit S E) (j : Time) (b : Bool) :
    mapAt D k u E (Wire.state D u j b) = node E j b := by
  unfold Wire.state
  split
  · next hj =>
    have he : j=0 := Fin.ext hj
    subst j
    cases b <;> simp [mapAt,atEnd,localMap,assignment,role,Function.uncurry,
      (distinct_uses D u).symm,coord,h.wrap]
  · next hj =>
    split
    · next hk =>
      have he : j=999 := Fin.ext hk
      subst j
      cases b <;> simp [mapAt,atEnd,localMap,assignment,role,Function.uncurry,
        (distinct_uses D u).symm,coord,node,parity]
    · next hk =>
      let l : Fin 998 := ⟨j.val-1,by omega⟩
      have he : innerTime l = j := Fin.ext (show j.val-1+1=j.val by omega)
      exact congrArg (fun r => node E r b) he

omit [Fintype W] in
theorem Circuit.endpoints (h : Circuit S E) (j : Step) (b : Bool) :
    mapAt D k u E (left D u j b)=(E j.castSucc).state false b ∧
    mapAt D k u E (direction D u j b)=(E j.castSucc).state true b := by
  unfold left direction
  split
  · next he =>
    rw [h.state_at,h.state_at,← h.step]
    simp [node,parity,he]
  · next he =>
    rw [h.state_at,h.state_at,← h.step]
    simp [node,parity,he]

end Turaudit.Transport
