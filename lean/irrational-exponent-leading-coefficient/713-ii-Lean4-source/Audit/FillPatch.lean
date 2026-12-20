module

public import Audit.FillLeaves

/-! Change precisely the variables marked by inactive leaf slots. Ownership implies no old variable changes, and uniqueness of slots prevents conflicting updates. -/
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
variable {v w : X → W} {r' : L → W} {y' : P → W} {g : E → Leaf W}

structure Patch (B : Wire.Family D t) (i : Fin n) (T : Tables s G q)
    (R : Finset W) (a : W) (v : X → W) (y : P → W) (r : L → W)
    (f g : E → Leaf W) : Prop where
  keep : ∀ e, B.leaf e=i → g e=f e
  fresh : ∀ e, B.leaf e≠i → Fresh t T R a v y r e (g e) ∧
    ∀ j, e≠j → Separate T (g e) (g j)

def changeAt (B : Wire.Family D t) (i : Fin n) (j : X) :=
  ∃ z : E × Bool, B.leaf z.1≠i ∧ slot t z=j

def replace (B : Wire.Family D t) (i : Fin n) (v : X → W) (g : E → Leaf W) (j : X) :=
  if h : changeAt B i j then tip g (Classical.choose h) else v j

theorem unchanged {j : X} (hj : old B i j) : ¬changeAt B i j := by
  rintro ⟨z,hh,rfl⟩
  exact hh ((owned B z).1.symm.trans hj.1)

omit [Fintype W] in
theorem keep_var {j : X} (hj : old B i j) : replace B i v g j=v j :=
  dite_eq_right (unchanged hj)

omit [Fintype W] in
theorem put_tip (z : E × Bool) (hz : B.leaf z.1≠i) :
    replace B i v g (slot t z)=tip g z := by
  have he : changeAt B i (slot t z) := ⟨z,hz,rfl⟩
  unfold replace
  rw [dite_eq_left he]
  exact congrArg (tip g) (B.leaf_unique (Classical.choose_spec he).2)

omit [Fintype W] in
theorem which (B : Wire.Family D t) (i : Fin n) (v : X → W) (g : E → Leaf W) (j : X) :
    replace B i v g j=v j ∨
    ∃ z : E × Bool, B.leaf z.1≠i ∧ slot t z=j ∧ replace B i v g j=tip g z := by
  by_cases h : changeAt B i j
  · obtain ⟨z,hz,rfl⟩ := h
    exact .inr ⟨z,hz,rfl,put_tip z hz⟩
  exact .inl (dite_eq_right h)

theorem Patch.site (hp : Patch B i T R a v y' r' f g)
    (hd : Active B i T R a u f y r) (e : E) : g e∈leaves T R a := by
  by_cases he : B.leaf e=i
  · rw [hp.keep e he]
    exact hd.leaf e he
  exact (hp.fresh _ he).1.mem

theorem Patch.place (hp : Patch B i T R a v y' r' f g)
    (hd : Active B i T R a u f y r) (hv : ∀ j, old B i j → v j=u j) (z : E × Bool) :
    replace B i v g (slot t z)=tip g z := by
  by_cases he : B.leaf z.1=i
  · have hh : old B i (slot t z) := he ▸ owned B z
    rw [keep_var hh,hv _ hh,hd.places z he]
    unfold tip
    rw [hp.keep _ he]
  exact put_tip _ he

theorem tip_field (T : Tables s G q) (g : E → Leaf W) (z : E × Bool) :
    tip g z=fields T (if z.2 then 3 else 1) (g z.1) := by
  rcases z with ⟨e,_|_⟩ <;> rfl

theorem Patch.avoid (hp : Patch B i T R a v y' r' f g)
    {z : E × Bool} (hz : B.leaf z.1≠i) (j : X) : tip g z≠v j := by
  rw [tip_field T]
  exact (hp.fresh _ hz).1.vars _ _

end Turaudit.ForestFill
