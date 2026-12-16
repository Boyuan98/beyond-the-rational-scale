module

public import Audit.QEPaid
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-! Passing uniform formulas between algebraic closures with locally named parameters. The source and target fields need not embed into one another. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.QE
open Finset MvPolynomial
open scoped Classical
open Local
universe u
variable {I : Type} {Ω : Type u} {Γ : Set (Ω → Prop)}
    {R : Type} [Field R] {K : Ω → Type} [∀ ω, Field (K ω)]
    {θ : ∀ ω, R → K ω}

theorem many (s : Finset (MvPolynomial I ℤ)) :
    ∃ n, ∀ {Ω : Type u} {Γ : Set (Ω → Prop)}
      {R : Type} [Field R] {K : Ω → Type} [∀ ω, Field (K ω)]
      {θ : ∀ ω, R → K ω}, Fields Γ θ → ∀ a : I → R,
      Witness Γ n (fun ω => ∀ p∈s, θ ω (value a p)=value (θ ω ∘ a) p) := by
  choose m hm using fun p : MvPolynomial I ℤ => paid.{u} p
  refine ⟨s.card*s.sup m,?_⟩
  intro Ω Γ R _ K _ θ g a
  exact join_witnesses s (fun p ω => θ ω (value a p)=value (θ ω ∘ a) p)
    (fun p hp => ((hm p) g a).weaken (le_sup hp))

theorem zero_test (g : Fields Γ θ) (x : R) :
    Witness Γ 2 (fun ω => x=0 ↔ θ ω x=0) := by
  by_cases h : x=0
  · subst x
    exact (g.zero.weaken (by decide : 1≤2)).map fun _ hx => iff_of_true rfl hx
  exact (g.nz h).map fun _ hx => iff_of_false h hx

def geometric (P : Form I) (a : I → R) :=
  P (AlgebraicClosure R) (algebraMap R (AlgebraicClosure R) ∘ a)

theorem zero_closed (a : I → R) (p : MvPolynomial I ℤ) :
    value (algebraMap R (AlgebraicClosure R) ∘ a) p=0 ↔ value a p=0 := by
  rw [←value_natural,map_eq_zero_iff _ (algebraMap R (AlgebraicClosure R)).injective]

theorem Uniform.transport {P : Form I} (h : Uniform P) :
    ∃ n, ∀ {Ω : Type u} {Γ : Set (Ω → Prop)}
      {R : Type} [Field R] {K : Ω → Type} [∀ ω, Field (K ω)]
      {θ : ∀ ω, R → K ω}, Fields Γ θ → ∀ a : I → R,
      Witness Γ n (fun ω => geometric P a ↔ geometric P (θ ω ∘ a)) := by
  obtain ⟨s,hs⟩ := h.basic
  obtain ⟨n,hn⟩ := many.{u} s
  refine ⟨n+s.card*2,?_⟩
  intro Ω Γ R _ K _ θ g a
  apply ((hn g a).both (join_witnesses s (fun p ω => value a p=0 ↔ θ ω (value a p)=0)
    (fun p _ => zero_test g _))).map
  intro ω hω
  apply hs
  intro p hp
  rw [zero_closed,zero_closed,←hω.1 p hp]
  exact hω.2 p hp

end Turaudit.QE
