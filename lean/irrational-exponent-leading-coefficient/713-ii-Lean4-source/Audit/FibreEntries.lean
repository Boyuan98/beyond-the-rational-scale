module

public import Audit.FibreSample

/-! List the generators explicitly: inactive input coordinates, active samples, inactive polynomials, and at most |J| minus 117 output coordinates per row and sample. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Fibre
open Finset Freedom OrbitRows Slice
open scoped Classical
variable {k b m : ℕ} {K : Type} [Field K]

abbrev Entries (b m : ℕ) (J T : Finset (Fin k)) :=
  ↥(univ \ J) ⊕ (Fin m × ↥J) ⊕ (Fin b × ↥(univ \ J) × Fin m) ⊕
    (Fin m × Fin b × ↥(J \ T))

def entries (J T : Finset (Fin k)) (p : Coef k b m → K) (c : Fin k → K)
    (x : Fin m → Fin k → K) : Entries b m J T → K :=
  Sum.elim (fun j => c j.val) <|
    Sum.elim (fun w => x w.1 w.2.val) <|
      Sum.elim (fun w => p (w.1,w.2.1.val,w.2.2))
        (fun w => run p (x w.1) w.2.1 w.2.2.val)

theorem entry_card (b m : ℕ) {J T : Finset (Fin k)} (h : T⊆J) :
    Fintype.card (Entries b m J T) =
      (k-J.card)+m*J.card+b*((k-J.card)*m)+m*(b*(J.card-T.card)) := by
  simp only [Entries,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,Fintype.card_coe,
    card_sdiff_of_subset h,card_sdiff_of_subset (subset_univ J),card_univ,add_assoc]

theorem room (k b m j t : ℕ) (hk : b*117+1=k) (hm : k<m)
    (hj : 0<j) (hj' : j<k) (ht : t=min j 117) :
    (k-j)+m*j+b*((k-j)*m)+m*(b*(j-t)) < m + b*(k*m) := by
  have h₁ : j≤b*t := by
    rw [ht]
    by_cases h : j≤117
    · rw [min_eq_left h]
      exact Nat.le_mul_of_pos_left j (by omega)
    rw [min_eq_right (le_of_not_ge h)]
    omega
  have h₂ : j-t+t=j := Nat.sub_add_cancel (by omega)
  have h₃ : k-j+j=k := Nat.sub_add_cancel (by omega)
  have h₄ : b*((k-j)*m)+m*(b*(j-t))+m*(b*t)=b*(k*m) := by
    calc
      _ = b*(((k-j)+(j-t+t))*m) := by ring
      _ = _ := by rw [h₂,h₃]
  have := Nat.mul_le_mul_left m h₁
  omega

end Turaudit.Fibre
