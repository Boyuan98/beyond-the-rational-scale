module

public import Audit.QEQuery

/-! The finite-fibre implication over an algebraic closure gives nonzero univariate equations already over the original field. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.QE
open Finset Polynomial
open scoped Classical
variable {I J : Type} {P : Query I J}

theorem Regular.output (h : Regular P) :
    ∃ S : Finset (Coeffs I J)[X], ∀ (K : Type) [Field K]
        (b : I → K) (a : J → K) (x : K), Realized P b a x →
      ∃ p∈S, p.map (read b a)≠0 ∧ (p.map (read b a)).eval x=0 := by
  have hg : Visible (genericQuery P) :=
    h (Coeffs I J)[X] (Polynomial.C ∘ shared J) (Polynomial.C ∘ named I) X
  obtain ⟨S,hs⟩ := hg.fibre
  refine ⟨S,?_⟩
  intro K _ b a x hF
  have hf : finiteAt (genericQuery P) (session b a) := by
    exact hF.1.subset (fun z hz => (at_query P b a z).mp hz)
  obtain ⟨p,hp,hn,he⟩ := hs (session b a) hf (up K x) ((at_query P b a _).mpr hF.2)
  change p.map ((up K).comp (read b a))≠0 at hn
  change (p.map ((up K).comp (read b a))).eval (up K x)=0 at he
  rw [←Polynomial.map_map] at hn
  rw [←Polynomial.map_map,eval_map_apply,map_eq_zero_iff _ (up K).injective] at he
  exact ⟨p,hp,fun hz => hn (by rw [hz,Polynomial.map_zero]),he⟩

end Turaudit.QE
