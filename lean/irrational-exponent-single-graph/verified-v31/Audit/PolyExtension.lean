module

public import Audit.PolyRoots
public import Audit.LiftFields
public import Audit.LocalInclude

/-! Compatibility of polynomial names in the two ground fields is proved coefficient by coefficient only up to the fixed degree. The auxiliary field names can vary with the model. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.PolyName
open Finset Polynomial Local
open scoped Classical
variable {Ω : Type*} {Γ : Set (Ω → Prop)} {u v b d : ℕ}
    {R : Type} [Field R] {K : Ω → Type} [∀ ω, Field (K ω)]
    {θ : ∀ ω, R → K ω} {σ : ∀ ω, K ω ≃+* K ω}
variable {E : Type} [Field E] {χ : ∀ ω, E → K ω} {ι : R →+* E}

structure Across (Γ : Set (Ω → Prop)) (ι : R →+* E)
    (θ : ∀ ω, R → K ω) (χ : ∀ ω, E → K ω) : Prop where
  fields : Fields Γ θ
  large : Fields Γ χ
  commutes : ∀ x, Witness Γ 1 (fun ω => χ ω (ι x)=θ ω x)

variable (h : Across Γ ι θ χ)

theorem Across.polynomial (h : Across Γ ι θ χ) {p : R[X]} (hp : p.natDegree≤d) :
    Witness Γ (1+1+(d+1)*1) (fun ω => via (χ ω) (p.map ι)=via (θ ω) p) := by
  have h₁ := join_witnesses (range (d+1))
    (fun i ω => χ ω (ι (p.coeff i))=θ ω (p.coeff i))
    (fun _ _ => h.commutes _)
  rw [card_range] at h₁
  apply ((h.fields.zero.both h.large.zero).both h₁).map
  intro ω hw
  apply ext ((dim _ _).trans (natDegree_map_le.trans hp)) ((dim _ _).trans hp)
  intro i hi
  rw [coeff hw.1.2,coeff hw.1.1,coeff_map]
  exact hw.2 i hi

theorem lifted [Algebra R E] (B : PowerBasis R E) [∀ ω, IsAlgClosed (K ω)]
    (g : Fields Γ θ) (hd : B.dim≤d) :
    Across (stage Γ (LiftNames.fieldCost d)) (algebraMap R E) θ
      (fun ω => LiftNames.lift B (θ ω)) := by
  exact ⟨g.stage (by unfold LiftNames.fieldCost;omega),LiftNames.fields B g hd,
    fun x => (LiftNames.base B g hd x).unit (by unfold LiftNames.fieldCost;omega)⟩

end Turaudit.PolyName
