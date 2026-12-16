module

public import Audit.SmallOrder
public import Audit.SmallRekey

/-! A pair projection is indexed by the omitted coordinate. Its exact fibres and supports survive relabelling of the three base lines. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Small
open Finset SimpleGraph Pairing Filter PowScale Real Topology
open scoped Classical
variable {W E : Type*} {S T : Finset E} {p : E → Twin W} {q Q n m : ℕ}
    {A : Option Bool → W} {v : W} {b : Bool} {s : W × W} {ρ : ℝ}
variable {L : Finset (Single W)} {U : Finset (Twin W)} {D B R H K F g : ℕ} {k : Bool}
variable {τ σ : Slot → Slot} {t u : Single W} {a : Slot} {P : Finset (Single W)}

def omitAt (a : Slot) (e : Single W) := match a with
  | none => across e
  | some b => joint (!b) e

theorem omit_eq : omitAt a t=omitAt a u ↔ ∀ j, j≠a → axis j t=axis j u := by
  rcases a with _|(_|_)
  · constructor
    · intro he j hj
      rcases j with _|(_|_)
      · exact (hj rfl).elim
      · exact (Prod.mk.inj he).1
      · exact (Prod.mk.inj he).2
    · exact fun h => Prod.ext (h (some false) (by decide)) (h (some true) (by decide))
  · constructor
    · intro he j hj
      rcases j with _|(_|_)
      · exact (Prod.mk.inj he).1
      · exact (hj rfl).elim
      · exact (Prod.mk.inj he).2
    · exact fun h => Prod.ext (h none (by decide)) (h (some true) (by decide))
  · constructor
    · intro he j hj
      rcases j with _|(_|_)
      · exact (Prod.mk.inj he).1
      · exact (Prod.mk.inj he).2
      · exact (hj rfl).elim
    · exact fun h => Prod.ext (h none (by decide)) (h (some false) (by decide))

theorem match_axis (τ : Slot → Slot) (a : Slot) :
    Matches (W:=W) τ (axis (τ a)) (axis a) := by
  intro t u
  rw [axis_reorder,axis_reorder]

theorem match_omit (ht : Function.Injective τ) (a : Slot) :
    Matches (W:=W) τ (omitAt (τ a)) (omitAt a) := by
  intro t u
  rw [omit_eq,omit_eq]
  constructor
  · intro h j hj
    obtain ⟨k,rfl⟩ := (Finite.injective_iff_surjective.mp ht) j
    simpa only [axis_reorder] using h k (fun e => hj (congrArg τ e))
  · intro h j hj
    rw [axis_reorder,axis_reorder]
    exact h _ (fun e => hj (ht e))

theorem joint_as (b : Bool) : (joint b : Single W → W × W) = omitAt (some (!b)) := by
  cases b <;> rfl

theorem slot_card : Fintype.card Slot = 3 := by simp [Slot]

end Turaudit.Small
