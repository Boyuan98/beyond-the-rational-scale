module

public import Audit.LiftLaws
public import Audit.LocalReturn

/-! Select in the common extension and return to the original ground field. The proof uses a separate commutation test for each of the selected images. -/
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
variable {p : ℕ}

def chosen (θ ψ : ∀ ω, R → K ω) (e : R ≃+* R) (x : R) (ω : Ω) :=
  ψ ω x=θ ω (e x)

def level (d b : ℕ) := Select.budget d (cost d) (max (b*2) (cost d+3))

theorem pick [Fintype R] [CharP E p] (h : PolyName.Across Γ ι θ χ)
    (g : Fields Γ ψ) (hc : ∀ x, (S x).card≤d)
    (hl : Select.Lists Γ S (equal ψ χ))
    (hp : d^4<p) (hb : Cons Γ (level d b)) :
    ∃ e : R ≃+* R, Cons (Γ ∪ Set.range (chosen θ ψ e)) b := by
  obtain ⟨e,_,he⟩ := Select.select_field ι hp (laws g h.large hc hl) (b:=b*2) hb
  refine ⟨e,Cons.pull _ he Set.subset_union_left (by decide) ?_⟩
  intro x
  have hw : Witness (Γ ∪ Set.range (fun x => equal ψ χ x (ι (e x)))) 1
      (fun ω => χ ω (ι (e x))=θ ω (e x)) := (h.commutes (e x)).extend Set.subset_union_left
  have hy : Witness (Γ ∪ Set.range (fun x => equal ψ χ x (ι (e x)))) 1
      (equal ψ χ x (ι (e x))) := old (Or.inr ⟨x,rfl⟩) (by decide)
  exact (hw.both hy).map fun _ hx => (Eq.symm hx.2).trans hx.1

end Turaudit.LiftSelect
