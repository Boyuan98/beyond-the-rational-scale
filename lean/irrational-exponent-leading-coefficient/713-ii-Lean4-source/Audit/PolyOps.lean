module

public import Audit.PolyBasics

/-! Field facts check a whole polynomial operation at once by checking each coefficient up to a degree bound. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.PolyName
open Finset Polynomial Local
open scoped Classical
variable {Ω : Type*} {Γ : Set (Ω → Prop)} {u v b d : ℕ}
    {R : Type} [Field R] {K : Ω → Type} [∀ ω, Field (K ω)]
    {θ : ∀ ω, R → K ω} {σ : ∀ ω, K ω ≃+* K ω}
variable (g : Fields Γ θ) {p q : R[X]}
open scoped BigOperators

def mulCost (d : ℕ) := 1+(2*d+1)*(1+(2*d+1)+(2*d+1))

include g

theorem add (hp : p.natDegree≤d) (hq : q.natDegree≤d) :
    Witness Γ (1+(d+1)*1) (fun ω =>
      via (θ ω) (p+q)=via (θ ω) p+via (θ ω) q) := by
  have h := join_witnesses (range (d+1)) (fun i ω =>
    θ ω (p.coeff i+q.coeff i)=θ ω (p.coeff i)+θ ω (q.coeff i))
    (fun i _ => g.add _ _)
  rw [card_range] at h
  apply (g.zero.both h).map
  intro ω hw
  apply ext ((dim _ _).trans ((natDegree_add_le _ _).trans (max_le hp hq)))
    ((natDegree_add_le _ _).trans (max_le ((dim _ _).trans hp) ((dim _ _).trans hq)))
  intro i hi
  rw [coeff hw.1,coeff_add,coeff_add,coeff hw.1,coeff hw.1]
  exact hw.2 i hi

theorem convolution (p q : R[X]) (i : ℕ) :
    Witness Γ (1+(i+1)+(i+1)) (fun ω =>
      θ ω ((p*q).coeff i)=∑ t∈antidiagonal i, θ ω (p.coeff t.1)*θ ω (q.coeff t.2)) := by
  let S := antidiagonal i
  have h := (g.sum S (fun t => p.coeff t.1*q.coeff t.2)).both
    (join_witnesses S (fun t ω => θ ω (p.coeff t.1*q.coeff t.2)=
      θ ω (p.coeff t.1)*θ ω (q.coeff t.2)) (fun _ _ => g.mul _ _))
  rw [show S.card=i+1 from Nat.card_antidiagonal _,Nat.mul_one] at h
  apply h.map
  intro ω hw
  rw [coeff_mul]
  exact hw.1.trans (sum_congr rfl hw.2)

theorem mul (hp : p.natDegree≤d) (hq : q.natDegree≤d) :
    Witness Γ (mulCost d) (fun ω =>
      via (θ ω) (p*q)=via (θ ω) p*via (θ ω) q) := by
  have h := join_witnesses (range (2*d+1)) (fun i ω =>
    θ ω ((p*q).coeff i)=∑ t∈antidiagonal i, θ ω (p.coeff t.1)*θ ω (q.coeff t.2))
    (u:=1+(2*d+1)+(2*d+1)) (fun i hi =>
      (convolution g p q i).weaken (by have := mem_range.mp hi;omega))
  rw [card_range] at h
  apply (g.zero.both h).map
  intro ω hw
  apply ext (d:=2*d) ((dim _ _).trans (natDegree_mul_le.trans (by omega)))
    (natDegree_mul_le.trans (by have := dim (θ ω) p; have := dim (θ ω) q;omega))
  intro i hi
  rw [coeff hw.1,coeff_mul (via _ p) (via _ q)]
  simp only [coeff hw.1]
  exact hw.2 i hi

end Turaudit.PolyName
