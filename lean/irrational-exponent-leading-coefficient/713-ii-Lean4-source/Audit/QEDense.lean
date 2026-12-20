module

public import Audit.QEThin

/-! A visible subset is either contained in the uniform exceptional variety, or contains its whole complement. The test works even if every guard specializes to zero. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.QE
open Finset MvPolynomial
open scoped Classical
variable {I R : Type} [CommRing R] {P : Env (MvPolynomial I R) → Prop}

def atTuple (P : Env (MvPolynomial I R) → Prop) (w : Env R) (x : I→w.K) := P (w.tuple x)

theorem generic_eval (S : Finset (MvPolynomial I R)) (w : Env R) (x : I → w.K)
    (hx : eval x (product S w)≠0) (p : MvPolynomial I R) (hp : p∈S) :
    (w.tuple x).φ p=0 ↔ MvPolynomial.map w.φ p=0 := by
  rw [Env.read_tuple]
  by_cases h : MvPolynomial.map w.φ p=0
  · rw [h,map_zero];exact iff_of_true rfl rfl
  rw [product,map_prod,prod_ne_zero_iff] at hx
  exact iff_of_false (hx p (mem_filter.mpr ⟨hp,h⟩)) h

theorem generic_pair (S : Finset (MvPolynomial I R)) (w : Env R) {x y : I → w.K}
    (hx : eval x (product S w)≠0) (hy : eval y (product S w)≠0) :
    Agrees S (w.tuple x) (w.tuple y) :=
  fun p hp => (generic_eval S w x hx p hp).trans (generic_eval S w y hy p hp).symm

theorem thin_iff (S : Finset (MvPolynomial I R)) (hs : ∀ x y, Agrees S x y → (P x ↔ P y))
    (w : Env R) :
    Thin (atTuple P w) ↔ ∀ x, atTuple P w x → eval x (product S w)=0 := by
  constructor
  · rintro ⟨p,hp,ht⟩ x hx
    by_contra hn
    obtain ⟨y,hy⟩ := anywhere _ (mul_ne_zero (product_ne S w) hp)
    rw [map_mul,mul_ne_zero_iff] at hy
    exact hy.2 (ht y ((hs _ _ (generic_pair S w hn hy.1)).mp hx))
  exact fun h => ⟨_,product_ne S w,h⟩

theorem Visible.bounds (h : Visible P) :
    ∃ D, ∀ w : Env R, Thin (atTuple P w) → Bound D (atTuple P w) := by
  obtain ⟨S,hs⟩ := h
  exact ⟨_,fun w ht => ⟨_,product_ne S w,product_degree S w,(thin_iff S hs w).mp ht⟩⟩

end Turaudit.QE
