module

public import Audit.QEOutput
public import Audit.EliminateTable

/-! Expand each univariate coefficient in the same monomials of the shared parameters. The constant monomial guarantees nonzero width. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.QE
open Finset Polynomial
open scoped Classical
open Matrix
variable {I J K : Type} [Field K]
abbrev Menu (I J : Type) := Finset (Coeffs I J)[X]

def depth (s : Menu I J) := s.sup Polynomial.natDegree+1

def terms (s : Menu I J) : Finset (I →₀ ℕ) :=
  insert 0 (s.biUnion (fun p => (range (depth s)).biUnion (fun n => (p.coeff n).support)))

theorem depth_pos (s : Menu I J) : 0<depth s := Nat.succ_pos _

theorem width_pos (s : Menu I J) : 0<(terms s).card :=
  card_pos.mpr ⟨_,mem_insert_self ..⟩

def item {A : Type} (s : Finset A) (i : Fin s.card) := (s.equivFin.symm i).val

theorem item_mem {A : Type} (s : Finset A) (i : Fin s.card) : item s i∈s :=
  (s.equivFin.symm i).property

theorem item_exists {A : Type} {s : Finset A} {x : A} (hx : x∈s) :
    ∃ i, item s i=x := ⟨s.equivFin ⟨x,hx⟩,by simp [item]⟩

theorem sum_item {A : Type} (s : Finset A) (f : A → K) :
    ∑ i, f (item s i)=∑ i∈s, f i :=
  (s.equivFin.symm.sum_comp fun i => f i.val).trans (sum_coe_sort s f)

def weight (b : I → K) (d : I →₀ ℕ) := ∏ i ∈ d.support, b i ^ d i

def row (s : Finset (I →₀ ℕ)) (a : J → K) (p : Coeffs I J) :=
  fun i => value a (p.coeff (item s i))

theorem expansion (s : Finset (I →₀ ℕ)) (b : I → K) (a : J → K)
    (p : Coeffs I J) (h : p.support⊆s) :
    row s a p ⬝ᵥ (weight b ∘ item s)=read b a p := by
  change ∑ i, value a (p.coeff (item s i)) * weight b (item s i) =
    MvPolynomial.eval₂ (value a) b p
  rw [sum_item s (fun d => value a (p.coeff d)*weight b d),MvPolynomial.eval₂_eq]
  symm
  apply sum_subset h
  intro i _ hi
  rw [MvPolynomial.notMem_support_iff.mp hi,map_zero,zero_mul]

end Turaudit.QE
