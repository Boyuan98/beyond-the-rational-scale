module

public import Audit.QEFinite
public import Audit.QEInteger

/-! A multivariate exceptional polynomial without a normal form expansion. All nonzero guards are multiplied and their joint degree is bounded before specialization. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.QE
open Finset MvPolynomial
open scoped Classical
variable {I K R : Type} [Field K] [CommRing R]

def Thin (P : (I → K) → Prop) :=
  ∃ p : MvPolynomial I K, p≠0 ∧ ∀ x, P x → eval x p=0

def Bound (D : ℕ) (P : (I → K) → Prop) :=
  ∃ p : MvPolynomial I K, p≠0 ∧ p.totalDegree≤D ∧ ∀ x, P x → eval x p=0

def Env.tuple (w : Env R) (x : I → w.K) : Env (MvPolynomial I R) :=
  ⟨w.K,eval₂Hom w.φ x⟩

theorem Env.read_tuple (w : Env R) (x : I → w.K) (p : MvPolynomial I R) :
    (w.tuple x).φ p=eval x (MvPolynomial.map w.φ p) := (eval_map ..).symm

def guards (S : Finset (MvPolynomial I R)) (w : Env R) :=
  S.filter (fun p => MvPolynomial.map w.φ p≠0)

def product (S : Finset (MvPolynomial I R)) (w : Env R) :=
  ∏ p∈guards S w, MvPolynomial.map w.φ p

theorem product_ne (S : Finset (MvPolynomial I R)) (w : Env R) : product S w≠0 :=
  prod_ne_zero_iff.mpr fun _ h => (mem_filter.mp h).2

theorem weight_le (f : R →+* K) (p : MvPolynomial I R) :
    (MvPolynomial.map f p).totalDegree ≤ p.totalDegree :=
  Finset.sup_mono (support_map_subset f p)

theorem product_degree (S : Finset (MvPolynomial I R)) (w : Env R) :
    (product S w).totalDegree ≤ ∑ p∈S, p.totalDegree := by
  apply le_trans _ (sum_le_sum_of_subset (filter_subset
    (fun p => MvPolynomial.map w.φ p≠0) S))
  unfold product guards
  generalize S.filter (fun p => MvPolynomial.map w.φ p≠0) = T
  induction T using Finset.induction_on with
  | empty => simp
  | insert p T h ih =>
    rw [prod_insert h,sum_insert h]
    exact (totalDegree_mul ..).trans (Nat.add_le_add (weight_le _ _) ih)

theorem anywhere [Infinite K] (p : MvPolynomial I K) (hp : p≠0) :
    ∃ x, eval x p≠0 := by
  by_contra! h
  exact hp (MvPolynomial.funext fun x => by rw [h,map_zero])

end Turaudit.QE
