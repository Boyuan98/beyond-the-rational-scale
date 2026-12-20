module

public import Audit.ProjectiveUnique

/-! A single common denominator clears every factor. Blank positions in a word carry the full denominator, so polynomials of every smaller degree are covered by the same identity. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Projective
open Finset Matrix Level OrbitRows Separation
open scoped Classical
variable {k n d : ℕ} {K R S : Type} [Field K] [CommRing R] [CommRing S]

def denom (x : Columns k R) := ∏ j, x j 2

def lifted (x : Columns k R) (t : Fin k) : Option (Coord k) → R
  | none => denom x
  | some l => x (t+l.1) (if l.2 then 1 else 0) * ∏ j∈univ.erase (t+l.1), x j 2

def term (x : Columns k R) (w : Word (Coord k) n) :=
  ∑ t : Fin k, ∏ i, lifted x t (w i)

def cleared (a : Param k n → R) (x : Columns k R) (u : Fin 117 → R) (i : Fin 117) :=
  (∑ w, term x w*a (i,w)) - denom x^n*u i

theorem denom_ne {x : Columns k K} (h : Open x) : denom x≠0 :=
  prod_ne_zero_iff.mpr (fun j _ => h j)

theorem lifted_eq {x : Columns k K} (h : Open x) (t : Fin k) (l : Option (Coord k)) :
    lifted x t l=denom x*letter (tuple (read x) t) l := by
  cases l with
  | none => simp [lifted,letter]
  | some l =>
    have he : letter (tuple (read x) t) (some l) =
        x (t+l.1) (if l.2 then 1 else 0) / x (t+l.1) 2 := by
      rcases l with ⟨v,e⟩
      cases e <;> rfl
    rw [he,lifted,denom,←mul_prod_erase _ _ (mem_univ (t+l.1)),mul_right_comm,
      mul_div_cancel₀ _ (h _)]

theorem term_eq {x : Columns k K} (h : Open x) (w : Word (Coord k) n) :
    term x w=denom x^n*row (tuple (read x)) w := by
  simp only [term,OrbitRows.row,OrbitRows.weight,lifted_eq h,prod_mul_distrib,prod_const,card_univ,
    Fintype.card_fin,mul_sum]

theorem cleared_iff (a : Param k n → K) {x : Columns k K} (h : Open x) (u : Fin 117 → K) :
    (∀ i, cleared a x u i=0) ↔ energy a (read x)=u := by
  rw [funext_iff]
  apply forall_congr'
  intro i
  simp only [cleared,energy,term_eq h,sub_eq_zero,mul_assoc,←mul_sum,
    mul_right_inj' (pow_ne_zero n (denom_ne h))]

end Turaudit.Projective
