module

public import Audit.BaseSampling

/-! Keep the actual three bases with each step before choosing a frame. All role reorderings use the same witness. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Subcritical
open Finset SimpleGraph Rect Cubic CycleGroup Turaudit.Small Filter PowScale
open scoped Classical
variable {W : Type*} [Fintype W] {H : Reln W} {G : SimpleGraph W}
    {x y w A : W} {a j K n R q L p : ℕ} {hn : R0.Legal n}
variable {t u : Record W} {S : Finset (Record W)} {all : Bool} {τ : Slot → Slot}
section
omit [Fintype W]

def pack3 (w : W) {S : Finset (W × W)} (t : Tri ↥S) : Record W :=
  (⟨fun b => if b then Pick.x S t.2.1 else Pick.x S t.1,Pick.x S t.2.2,w⟩,
    Rich.atRole (Pick.rowTriple (Pick.y S) t))

theorem pack_inj (w : W) (S : Finset (W × W)) :
    Function.Injective (pack3 w (S:=S)) := by
  intro u t he
  obtain ⟨he,hf⟩ := Prod.mk.inj he
  exact Prod.ext (Subtype.ext (Prod.ext (congrFun hf (some false))
    (congrFun (congrArg Low.Step.r he) false)))
    (Prod.ext (Subtype.ext (Prod.ext (congrFun hf (some true))
      (congrFun (congrArg Low.Step.r he) true))) (Subtype.ext
        (Prod.ext (congrFun hf none) (congrArg Low.Step.z he))))

def changeOrder (τ : Slot → Slot) (t : Record W) : Record W := (reorder τ t.1,t.2 ∘ τ)

theorem change_id (t : Record W) : changeOrder id t=t := rfl

theorem change_pack (w : W) (τ : Slot → Slot) {S : Finset (W × W)} (p : Tri ↥S) :
    changeOrder τ (pack3 w p) = pack3 w (turn3 τ p) := by
  have hx (a : Slot) : axis a (pack3 w (turn3 τ p)).1 = axis (τ a) (pack3 w p).1 := by
    have hv (r : Tri ↥S) (b : Slot) :
        axis b (pack3 w r).1=Pick.x S (Rich.atRole r b) := by rcases b with _|(_|_) <;> rfl
    rw [hv,hv,at_turn]
  apply Prod.ext
  · exact Low.move_eq (a:=none) (b:=some false) (c:=some true) rfl (hx none).symm
      (hx (some false)).symm (hx (some true)).symm (by rintro (_|(_|_)) <;> simp)
  · funext a
    change Rich.atRole (Pick.rowTriple (Pick.y S) p) (τ a) =
      Rich.atRole (Pick.rowTriple (Pick.y S) (turn3 τ p)) a
    rw [at_points,at_points,at_turn]
end

def actions (H : Reln W) (j : ℕ) (t : Record W) :=
  ∀ a, (t.2 a,axis a t.1) ∈ menu H j t.1.w

theorem actions_pack (p : Tri ↥(menu H j w)) : actions H j (pack3 w p) := by
  rintro (_|(_|_))
  · exact p.2.2.property
  · exact p.1.property
  · exact p.2.1.property

theorem incident (h : actions H j t) (a : Slot) :
    t.1.w ≠ t.2 a ∧ H t.1.w (axis a t.1) ∧ H (t.2 a) (axis a t.1) :=
  (in_code H).mp (in_menu.mp (h a)).2

end Turaudit.Subcritical
