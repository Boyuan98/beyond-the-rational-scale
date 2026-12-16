module

public import Audit.LiftOperations

/-! Simulated field facts include all non-equalities. The inverse in the extension is checked as a witness, without assuming the simulation is an injective function on every assignment. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.LiftNames
open Finset Polynomial Local PolyName
open scoped Classical
variable {R E : Type} [Field R] [Field E] [Algebra R E] (B : PowerBasis R E)
    {d : ℕ} {p q : R[X]}
variable {Ω : Type*} {Γ : Set (Ω → Prop)}
    {K : Ω → Type} [∀ ω, Field (K ω)] [∀ ω, IsAlgClosed (K ω)]
    {θ : ∀ ω, R → K ω} (g : Fields Γ θ) (hd : B.dim≤d)

def fieldCost (d : ℕ) := 3*opCost d+1

include g hd

theorem zero : Witness Γ (opCost d+1) (fun ω => lift B (θ ω) 0=0) := by
  apply ((base B g hd 0).both g.zero).map
  intro ω h
  simpa [h.2] using h.1

theorem one : Witness Γ (opCost d+1) (fun ω => lift B (θ ω) 1=1) := by
  apply ((base B g hd 1).both g.one).map
  intro ω h
  simpa [h.2] using h.1

theorem ne {x y : E} (hne : x≠y) :
    Witness Γ (fieldCost d) (fun ω => lift B (θ ω) x≠lift B (θ ω) y) := by
  have h := ((add B g hd (x-y) y).both (mul B g hd (x-y) (x-y)⁻¹)).both (one B g hd)
  apply h.weaken (v:=fieldCost d) (by unfold fieldCost;omega) |>.map
  rintro ω ⟨⟨ha,hm⟩,ho⟩ he
  rw [sub_add_cancel,he] at ha
  have h₀ : lift B (θ ω) (x-y)=0 :=
    add_right_cancel (ha.symm.trans (zero_add _).symm)
  rw [mul_inv_cancel₀ (sub_ne_zero.mpr hne),ho,h₀,zero_mul] at hm
  exact one_ne_zero hm

theorem fields :
    Fields (stage Γ (fieldCost d)) (K:=K) (fun ω => lift B (θ ω)) := by
  intro f
  cases f with
  | zero => exact (zero B g hd).unit (by unfold fieldCost;omega)
  | one => exact (one B g hd).unit (by unfold fieldCost;omega)
  | add x y => exact (add B g hd x y).unit (by unfold fieldCost;omega)
  | mul x y => exact (mul B g hd x y).unit (by unfold fieldCost;omega)
  | ne x y h => exact (ne B g hd h).unit (le_refl _)

end Turaudit.LiftNames
