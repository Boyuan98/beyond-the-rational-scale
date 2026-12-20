module

public import Audit.LiftEnlarge
public import Audit.EliminateResult

/-! From bounded polynomial lists to one field automorphism. All consistency and characteristic thresholds are fixed before the input field or the assignment is used. -/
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
variable [Fintype R] [CharP R p] [Fact p.Prime]

theorem select (g : Fields Γ θ) (h : PolyName.Lists Γ θ σ d u ps)
    (hp : (d*d)^4<p) (hb : Cons Γ (requirement d u b)) :
    ∃ e : R ≃+* R, Cons (Γ ∪ Set.range (chosen θ (fun ω => σ ω ∘ θ ω) e)) b := by
  let ι := fun ω => algebraMap (K ω) (AlgebraicClosure (K ω))
  have ht : Fields Γ (K:=fun ω => AlgebraicClosure (K ω)) (fun ω => ι ω ∘ σ ω ∘ θ ω) :=
    (g.compose (fun ω => (σ ω).toRingHom)).compose ι
  obtain ⟨e,he⟩ := closed (g.compose ι) ht h.bounded h.degree h.nz
    (enlarged h ι) hp hb
  exact ⟨e,returnTo ι he⟩

def threshold (v r n : ℕ) := (Eliminate.length v r n*Eliminate.length v r n)^4
def need (v r n u b : ℕ) :=
  requirement (Eliminate.length v r n) (Eliminate.cost v r n u) b

theorem vector {r n : ℕ} [NeZero r] (hv : 0<v)
    (g : Fields Γ θ) (A : Eliminate.Table v r n R)
    {B : ∀ ω, Eliminate.Row v (K ω)}
    (hs : ∀ y, Witness Γ u (fun ω =>
      Eliminate.Test A (B ω) (θ ω) (σ ω (θ ω y)) y))
    (hp : threshold v r n<p) (hb : Cons Γ (need v r n u b)) :
    ∃ e : R ≃+* R, Cons (Γ ∪ Set.range (chosen θ (fun ω => σ ω ∘ θ ω) e)) b :=
  select g (Eliminate.lists hv g A hs) hp hb

end Turaudit.LiftSelect
