module

public import Audit.LiftCandidates

/-! For algebraically closed assignment fields all splitting and lift requirements are now consequences of the polynomial lists and field facts. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.LiftSelect
open Finset Local Polynomial
open scoped Classical
variable {Ω : Type*} {Γ : Set (Ω → Prop)} {u v b d : ℕ}
    {R : Type} [Field R] {K : Ω → Type} [∀ ω, Field (K ω)]
    {θ : ∀ ω, R → K ω} {σ : ∀ ω, K ω ≃+* K ω}
variable {E : Type} [Field E] {χ : ∀ ω, E → K ω} {ι : R →+* E}
variable {ψ : ∀ ω, R → K ω} {S : R → Finset E}
variable {p : ℕ} {ps : R → Finset R[X]}
variable [Fintype R] [∀ ω, IsAlgClosed (K ω)]

def requirement (d u b : ℕ) :=
  level (d*d) b * expense d u * LiftNames.fieldCost d.factorial

theorem closed [CharP R p] [Fact p.Prime] (h : Fields Γ θ) (g : Fields Γ ψ)
    (hc : ∀ x, (ps x).card≤d)
    (hd : ∀ x, ∀ q∈ps x, q.natDegree≤d)
    (hn : ∀ x, ∀ q∈ps x, q≠0)
    (hr : ∀ x, Witness Γ u (fun ω => PolyName.Root (θ ω) (ψ ω x) (ps x)))
    (hp : (d*d)^4<p) (hb : Cons Γ (requirement d u b)) :
    ∃ e : R ≃+* R, Cons (Γ ∪ Set.range (chosen θ ψ e)) b := by
  obtain ⟨F,hF,cF,aF,B,hB,_,_,_,hs⟩ := Select.common_splitting R p d
  let : CharP F p := charP_of_injective_algebraMap (algebraMap R F).injective p
  have h₀ : 1≤LiftNames.fieldCost d.factorial := by unfold LiftNames.fieldCost;omega
  have h₁ := PolyName.lifted B h (B.finrank.symm.trans hB).le
  have h₂ : Cons (stage Γ (LiftNames.fieldCost d.factorial)) (level (d*d) b*expense d u) :=
    hb.stage (le_refl _)
  obtain ⟨e,he⟩ := from_pool h₁ (g.stage h₀) hc hd hn hs
    (fun x => (hr x).extend (base_stage _ h₀)) hp h₂
  exact ⟨e,Cons.undo _ he h₀⟩

end Turaudit.LiftSelect
