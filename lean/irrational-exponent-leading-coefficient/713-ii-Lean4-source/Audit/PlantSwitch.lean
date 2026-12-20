module

public import Audit.PlantTree

/-! All three visible switch entries can be chosen after assigning the test variables. Only the base index needs to be selected outside their image; both translated values lie outside the full variable set. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Plant
open Selector Finset Transport Boards Routing Wire SimpleGraph
open scoped Classical
variable {V X : Type*} {C : Selector.Comp V} {N : ℝ} {p : Plan C N} {x : X → ↥p.W}

theorem fresh_base [Fintype X] (x : X → ↥p.W) (h : (Fintype.card X:ℝ) < finalSize N) :
    ∃ z : ↥p.W, ∀ j, x j ≠ z := by
  have he : Fintype.card X < Fintype.card (↥p.W) := by
    rw [Fintype.card_coe]
    exact_mod_cast h.trans_le p.big
  by_contra! hf
  exact he.not_ge (Fintype.card_le_of_surjective x hf)

def sw (p : Plan C N) (z : ↥p.W) : Option Bool → V
  | none => z.val
  | some i => p.R.U i z

def values (p : Plan C N) (x : X → ↥p.W) (z : ↥p.W) : X ⊕ Option Bool → V :=
  Sum.elim (fun j => (x j).val) (sw p z)

theorem outside (p : Plan C N) (z a : ↥p.W) (i : Bool) : a.val ≠ p.R.U i z :=
  fun he => p.proper.extra i z (he ▸ a.property)

theorem sw_inj (p : Plan C N) (z : ↥p.W) : Function.Injective (sw p z) := by
  rintro (_|i) (_|j) he
  · rfl
  · exact (outside p z z j he).elim
  · exact (outside p z z i he.symm).elim
  · cases i <;> cases j
    · rfl
    · exact (p.R.distinct z he).elim
    · exact (p.R.distinct z he.symm).elim
    · rfl

theorem values_inj {z : ↥p.W} (hx : Function.Injective x) (hz : ∀ j, x j≠z) :
    Function.Injective (values p x z) := by
  apply Wire.sum_inj (Subtype.val_injective.comp hx) (sw_inj p z)
  rintro j (_|i) he
  · exact hz j (Subtype.ext he)
  · exact outside p z (x j) i he

end Turaudit.Plant
