import KWZ.Sample
import KWZ.PartialScale

/-!
# A finite reversal estimate for the actual four-step test
The Hamming triangle inequality may be averaged directly over the first
start, so no popular closing value or exceptional set of middle terms is needed.
-/
namespace KWZ.Stability.PartialTable
open Equiv Finset
noncomputable section
variable {X : Type*} [Fintype X] {T : X → Perm X} {s : Table X}

lemma reverse_bound (hi : ∀ x y, T x (T x y) = y) (P : Perm X) :
    Fintype.card X * ham P P⁻¹ ≤ 2 * err (rowPair T P) := by
  have h₀ : ∀ x, (T x)⁻¹ = T x := fun x => inv_eq_of_mul_eq_one_right (invol_prod hi x)
  have h (x : X) : ham P P⁻¹ ≤ 2*ham (T (T x (P x))) P := by
    let R := T (T x (P x))
    have he : R⁻¹ = R := h₀ _
    have hh : ham R P⁻¹ = ham R P := by rw [← ham_inv R P,he]
    change ham P P⁻¹ ≤ 2 * ham R P
    exact (ham_tri P R P⁻¹).trans (by rw [hh,ham_symm P R];omega)
  rw [err_prod,mul_sum]
  simpa only [sum_const,card_univ,smul_eq_mul] using sum_le_sum (s := univ) (fun x _ => h x)

lemma total_reverse (hi : ∀ x y, T x (T x y) = y) :
    Fintype.card X * (∑ e, commErrors (shifted T e)) ≤ 2 * err (experiment T T) := by
  have h₀ : ∀ x, (T x)⁻¹ = T x := fun x => inv_eq_of_mul_eq_one_right (invol_prod hi x)
  rw [err_prod,mul_sum,mul_sum]
  apply sum_le_sum
  intro e _
  rw [err_prod,commErrors,mul_sum,mul_sum]
  apply sum_le_sum
  rintro ⟨a,c⟩ _
  have h := reverse_bound hi (T a * T e * T c)
  simp only [mul_inv_rev,h₀,← mul_assoc] at h
  change Fintype.card X * ham (T e * T a * (T e * T c)) (T e * T c * (T e * T a)) ≤ _
  rw [mul_assoc (T e) (T a),mul_assoc (T e) (T c),ham_left,← mul_assoc,← mul_assoc]
  exact h

lemma total_holes (ht : Turn s) :
    (∑ e, err (Defined (shift s e))) ≤ 2*Fintype.card X*err (Defined s) := by
  let h := fun e x => ∃ y, s e x = some y
  have hx (e : X) : err (Defined (shift s e)) ≤ err (Defined s) + Fintype.card X * err (h e) := by
    let p := fun z : X × X => h e (perm ht z.1 z.2)
    have hp : err p = Fintype.card X * err (h e) := by
      rw [err_prod]
      have hu (a : X) : err (fun x => p (a,x)) = err (h e) := err_equiv (perm ht a) (h e)
      simp only [hu,sum_const,card_univ,smul_eq_mul]
    rw [← hp]
    apply le_trans (err_mono ?_) (err_and (Defined s) p)
    rintro z ⟨⟨v,hv⟩,⟨w,hw⟩⟩
    have he : perm ht z.1 z.2 = v := fill_spec hv
    refine ⟨w,?_⟩
    rw [he] at hw
    simp [shift,hv,hw]
  apply (sum_le_sum (s := univ) (fun e _ => hx e)).trans
  have hh : (∑ e, err (h e)) = err (Defined s) := (err_prod (Defined s)).symm
  rw [sum_add_distrib,← mul_sum,hh,sum_const,card_univ,smul_eq_mul]
  exact le_of_eq (by ring)

end
end KWZ.Stability.PartialTable
