module

public import Audit.QERows

/-! Each successful specialization gives a vector equation and a nonzero scalar coefficient using the same shared row of monomials. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.QE
open Finset Polynomial
open scoped Classical
open Matrix
variable {I J R K : Type} [Field R] [Field K]

def outputRows (s : Menu I J) (a : R → J → R) :
    Eliminate.Table (terms s).card (depth s) s.card R :=
  fun y l m => row (terms s) (a y) ((item s l).coeff m.val)

theorem entry {s : Menu I J} {p : (Coeffs I J)[X]} (hp : p∈s)
    (b : I → K) (a : J → K) (m : Fin (depth s)) :
    row (terms s) a (p.coeff m.val) ⬝ᵥ (weight b ∘ item (terms s)) =
    (p.map (read b a)).coeff m.val := by
  rw [coeff_map]
  apply expansion
  intro d hd
  exact mem_insert_of_mem (mem_biUnion.mpr ⟨p,hp,mem_biUnion.mpr ⟨m.val,mem_range.mpr m.isLt,hd⟩⟩)

theorem into_table (s : Menu I J) (b : I → K) (a : R → J → R) (θ : R → K) (x : K) (y : R)
    (he : ∃ p∈s, p.map (read b (θ ∘ a y)) ≠ 0 ∧ (p.map (read b (θ ∘ a y))).eval x=0)
    (hn : ∀ l m, θ ∘ outputRows s a y l m=
      row (terms s) (θ ∘ a y) ((item s l).coeff m.val)) :
    Eliminate.Test (outputRows s a) (weight b ∘ item (terms s)) θ x y := by
  obtain ⟨p,hp,hz,hv⟩ := he
  obtain ⟨l,rfl⟩ := item_exists hp
  let q := (item s l).map (read b (θ ∘ a y))
  have hd : q.natDegree < depth s :=
    natDegree_map_le.trans_lt (Nat.lt_succ_of_le (le_sup hp))
  refine ⟨l,?_,?_⟩
  · rw [sum_dotProduct]
    change q.eval x=0 at hv
    rw [eval_eq_sum_range' hd,←Fin.sum_univ_eq_sum_range] at hv
    apply Eq.trans _ hv
    apply sum_congr rfl
    intro m _
    rw [smul_dotProduct,hn,entry hp,smul_eq_mul,mul_comm]
  refine ⟨⟨q.natDegree,hd⟩,?_⟩
  rw [hn,entry hp]
  exact (coeff_natDegree (p:=q)).symm ▸ (leadingCoeff_ne_zero.mpr hz)

end Turaudit.QE
