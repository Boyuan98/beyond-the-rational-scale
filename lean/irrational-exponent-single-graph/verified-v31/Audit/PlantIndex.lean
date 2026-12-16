module

public import Audit.PlantSlots

/-! The two visible states really give different switches when the test list is nonempty. The remaining early indices are injective by the disjointness of the three frame roles. -/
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

def assigned (n : ℕ) (A : Type*) (T : Tables s G q) (a : Option J → W)
    (b : X ⊕ Option Bool → W) (c : J → W) : Stable n A X J → W
  | .v => T.P.v
  | .o => T.B.origin
  | .anchor => a none
  | .leaf e false => a (some e)
  | .leaf e true => c e
  | .right (.inl .h) => b (.inr none)
  | .right (.inl (.s i)) => b (.inr (some (decide (i.val≠0))))
  | .right (.inl (.var x)) => b (.inl x)
  | _ => T.P.v

def basePoint (T : Tables s G q) (i : Bool) := if i then T.B.origin else T.P.v

def payload (T : Tables s G q) (a : Option J → W) (b : X ⊕ Option Bool → W)
    (c : J → W) : Slot X J → W := Sum.elim (basePoint T) (Sum.elim a (Sum.elim b c))

theorem assigned_put (hn : 0<n) (A : Type*) (T : Tables s G q) (a : Option J → W)
    (b : X ⊕ Option Bool → W) (c : J → W) (z : Slot X J) :
    assigned n A T a b c (Plant.put n A z) = payload T a b c z := by
  rcases z with (_|_)|((_|e)|((x|(_|(_|_)))|e)) <;> first
    | rfl
    | simp [assigned,Plant.put,payload,hn.ne']

structure Distinct (T : Tables s G q) (a : Option J → W) (b : X ⊕ Option Bool → W)
    (c : J → W) : Prop where
  first : Function.Injective a
  right : Function.Injective b
  colour : Function.Injective c
  ax : ∀ i, a i ∈ T.indices .A
  bx : ∀ i, b i ∈ T.indices .B
  cx : ∀ i, c i ∈ T.indices .C

theorem base_inj (T : Tables s G q) : Function.Injective (basePoint T) := by
  have ht := T.base.2.2.2.2.2.1
  rintro (_|_) (_|_) he
  · rfl
  · exact (ht he).elim
  · exact (ht he.symm).elim
  · rfl

theorem base_clear {x : W} {f : Wire.Frame} (hx : x∈T.indices f) (i : Bool) :
    basePoint T i ≠ x := by
  cases i
  · exact (Tables.not_special hx).1.symm
  · exact (Tables.not_special hx).2.symm

theorem Distinct.payload_inj (h : Distinct T a b c) : Function.Injective (payload T a b c) := by
  apply Wire.sum_inj (base_inj T)
  · apply Wire.sum_inj h.first
    · exact Wire.sum_inj h.right h.colour (fun i j => Tables.separate (h.bx i) (h.cx j) (by decide))
    · rintro i (j|j)
      · exact Tables.separate (h.ax i) (h.bx j) (by decide)
      · exact Tables.separate (h.ax i) (h.cx j) (by decide)
  · rintro i (j|j|j)
    · exact base_clear (h.ax j) i
    · exact base_clear (h.bx j) i
    · exact base_clear (h.cx j) i

theorem Distinct.index (h : Distinct T a b c) (hn : 0<n) (A : Type*) :
    Set.InjOn (assigned n A T a b c) initial := by
  intro u hu v' hv he
  obtain ⟨i,rfl⟩ := all_initial hu
  obtain ⟨j,rfl⟩ := all_initial hv
  rw [assigned_put hn,assigned_put hn] at he
  exact congrArg _ (h.payload_inj he)

end Turaudit.Plant
