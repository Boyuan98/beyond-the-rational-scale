module

public import Audit.QEClosed
public import Audit.FreedomDependent

/-! In an arbitrary algebraically closed ambient field, density forces every tuple independent over the coefficients to satisfy the tested formula. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.QE
open Finset MvPolynomial
open scoped Classical
variable {I R : Type} [CommRing R] {P : Env (MvPolynomial I R) → Prop}

theorem indep_avoids {K E : Type} [Field K] [Field E] [Algebra E K] (g : R →+* E)
    (x : I → K) (hx : AlgebraicIndependent E x) (p : MvPolynomial I R) :
    eval x (MvPolynomial.map ((algebraMap E K).comp g) p)=0 →
      MvPolynomial.map ((algebraMap E K).comp g) p=0 := by
  rw [←MvPolynomial.map_map,eval_map]
  intro he
  have hm : aeval x (MvPolynomial.map g p)=0 := he
  rw [algebraicIndependent_iff.mp hx _ hm,map_zero]

theorem Visible.independent (h : Visible P) (w : Env R) {E : Type} [Field E] [Algebra E w.K]
    (g : R →+* E) (hg : (algebraMap E w.K).comp g=w.φ)
    (hd : ¬Thin (atTuple P w)) (x : I → w.K) (hx : AlgebraicIndependent E x) :
    P (w.tuple x) := by
  obtain ⟨s,hs⟩ := h
  rw [thin_iff s hs w] at hd
  push Not at hd
  obtain ⟨y,hy,hny⟩ := hd
  apply (hs (w.tuple x) (w.tuple y) ?_).mpr hy
  intro p hp
  apply Iff.trans _ (generic_eval s w y hny p hp).symm
  rw [Env.read_tuple]
  constructor
  · rw [←hg]
    exact indep_avoids g x hx p
  intro he
  rw [he,map_zero]
  rfl

end Turaudit.QE
