module

public import Audit.QEDense

/-! Being contained in some proper algebraic hypersurface is itself a visible condition. Only coefficients of the finitely many tests are needed. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.QE
open Finset MvPolynomial
open scoped Classical
variable {I R : Type} [CommRing R] {P : Env (MvPolynomial I R) → Prop}

theorem all_zero (p : MvPolynomial I R) : Visible (fun w : Env R => MvPolynomial.map w.φ p=0) := by
  have h := all fun i : ↥p.support => atom (p.coeff i.val)
  apply h.iff
  intro w
  constructor
  · intro he
    ext d
    rw [coeff_map]
    change w.φ (p.coeff d)=0
    by_cases hd : d∈p.support
    · exact he ⟨d,hd⟩
    rw [notMem_support_iff.mp hd,map_zero]
  intro he i
  rw [←coeff_map,he]
  rfl

theorem Visible.thin (h : Visible P) :
    Visible (fun w : Env R => Thin (atTuple P w)) := by
  obtain ⟨S,hs⟩ := h
  choose T ht using fun p : MvPolynomial I R => all_zero p
  let U := S.biUnion T
  have forward : ∀ w z, Agrees U w z → Thin (atTuple P w) → Thin (atTuple P z) := by
    intro w z he hw
    apply (thin_iff S hs z).mpr
    intro x hx
    by_contra hn
    obtain ⟨y,hy⟩ := anywhere _ (product_ne S w)
    apply hy
    apply (thin_iff S hs w).mp hw
    apply (hs (w.tuple y) (z.tuple x) ?_).mpr hx
    intro p hp
    exact (generic_eval S w y hy p hp).trans ((ht p w z
      (fun a ha => he a (mem_biUnion.mpr ⟨_,hp,ha⟩))).trans
        (generic_eval S z x hn p hp).symm)
  exact ⟨U,fun w z he => ⟨forward w z he,forward z w fun _ hr => (he _ hr).symm⟩⟩

end Turaudit.QE
