module

public import Audit.LiftClosed
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-! Extend the target of an assignment to an algebraically closed field. Roots and inequalities are preserved by the inclusion. No automorphism of the closure needs to be chosen. -/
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
variable {F : Ω → Type} [∀ ω, Field (F ω)]

theorem via_map {K L : Type} [Field K] [Field L] (ι : K →+* L)
    (φ : R → K) (q : R[X]) :
    PolyName.via (ι ∘ φ) q=(PolyName.via φ q).map ι := by
  simp [PolyName.via,Polynomial.map_sum]

theorem enlarged (h : PolyName.Lists Γ θ σ d u ps) (e : ∀ ω, K ω →+* F ω) (x : R) :
    Witness Γ u (fun ω => PolyName.Root (e ω ∘ θ ω) (e ω (σ ω (θ ω x))) (ps x)) := by
  apply (h.vanishes x).map
  rintro ω ⟨q,hq,h₀⟩
  refine ⟨q,hq,?_⟩
  rw [via_map,eval_map_apply,h₀,map_zero]

theorem returnTo (e : ∀ ω, K ω →+* F ω) {a : R ≃+* R}
    (h : Cons (Γ ∪ Set.range (chosen (fun ω => e ω ∘ θ ω)
      (fun ω => e ω ∘ σ ω ∘ θ ω) a)) b) :
    Cons (Γ ∪ Set.range (chosen θ (fun ω => σ ω ∘ θ ω) a)) b := by
  apply Cons.pull _ (h.reduce (show b*1≤b by simp)) Set.subset_union_left (by decide)
  intro x
  have hw := old (show chosen (fun ω => e ω ∘ θ ω) (fun ω => e ω ∘ σ ω ∘ θ ω) a x ∈
    Γ ∪ Set.range (chosen (fun ω => e ω ∘ θ ω) (fun ω => e ω ∘ σ ω ∘ θ ω) a)
    from Or.inr ⟨_,rfl⟩) (show 1≤1 from le_rfl)
  exact hw.map fun ω he => (e ω).injective he

end Turaudit.LiftSelect
