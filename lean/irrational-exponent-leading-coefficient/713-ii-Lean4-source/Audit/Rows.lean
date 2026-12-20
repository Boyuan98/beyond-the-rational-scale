module

public import Audit.Recovery
public import Mathlib.Algebra.Polynomial.Degree.IsMonicOfDegree

/-! Shorter construction of the two trace slots of §3.2.
For t=deg M we use Z^(s-t) M instead of a repeated conjugate product.
This preserves all required pointwise identities. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Trace
open Module Polynomial Finset IntermediateField
open scoped IntermediateField
variable {F L : Type*} [Field F] [Field L] [Algebra F L]
  {s : ℕ} {g : Fˣ} {z : L} {c : F}

theorem numerator_coeff (T : L →ₗ[F] F) (u z : L) {j : ℕ} (hj : j < s) :
    (numerator T u z s).coeff j = T (u*z^(s-1-j)) := by
  unfold numerator
  rw [finsetSum_coeff,sum_eq_single (s-1-j)]
  · rw [coeff_C_mul_X_pow,ite_eq_left (by omega)]
  · intro i hi hne
    rw [mem_range] at hi
    rw [coeff_C_mul_X_pow,ite_eq_right (by omega)]
  · exact fun h => (h (mem_range.mpr (by omega))).elim

theorem prescribe (σ : L ≃ₐ[F] L) (heig : σ z = algebraMap F L (g : F)*z)
    (hz : z ≠ 0) (hg : orderOf g = s) (hs : 0 < s)
    (hn : (finrank F L : F) ≠ 0) {Q : F[X]} (hQ : Q.natDegree < s) :
    ∃ u : L, numerator (meanTrace F) u z s = Q := by
  let a : Fin s → F := fun i => ((↑(g^i.val) : F))⁻¹
  let b : Fin s → L := fun i => (z^i.val)⁻¹
  have hi : Function.Injective a := by
    intro i j h
    have he : g^i.val = g^j.val := Units.ext (inv_injective h)
    have hh := pow_eq_pow_iff_modEq.mp he
    rw [hg] at hh
    exact Fin.ext (by simpa only [Nat.ModEq,Nat.mod_eq_of_lt i.isLt,Nat.mod_eq_of_lt j.isLt]
      using hh)
  have ha : ∀ i, a i ≠ 0 := fun i => inv_ne_zero (Units.ne_zero _)
  have hb : ∀ i, b i ≠ 0 := fun i => inv_ne_zero (pow_ne_zero _ hz)
  have he : ∀ i, σ (b i) = algebraMap F L (a i)*b i := by
    intro i
    simp only [a,b,map_inv₀,map_pow,heig,Units.val_pow_eq_pow_val,mul_pow,mul_inv]
  obtain ⟨u,hu⟩ := all_coordinates hn hi ha hb he (fun i => Q.coeff (s-1-i.val))
  refine ⟨u,?_⟩
  ext j
  by_cases hj : j < s
  · rw [numerator_coeff _ _ _ hj]
    have hh := congrFun hu (⟨s-1-j,by omega⟩ : Fin s)
    simpa only [coord,b,div_inv_eq_mul,show s-1-(s-1-j)=j by omega] using hh
  · rw [coeff_eq_zero_of_natDegree_lt
      ((numerator_degree _ _ _ hs).trans_le (le_of_not_gt hj)),
      coeff_eq_zero_of_natDegree_lt (hQ.trans_le (le_of_not_gt hj))]

theorem base_denominator (σ : L ≃ₐ[F] L) (heig : σ z = algebraMap F L (g : F)*z)
    (hz : z ≠ 0) (hg : orderOf g = s) (hs : 0 < s) (hc : z^s = algebraMap F L c)
    (hout : ∀ b : F,algebraMap F L b ≠ z) (b : F) : b^s-c ≠ 0 := by
  obtain ⟨_,hirr⟩ := binomial_minpoly σ heig hz hs hg hc
  intro he
  have hpoly : (X^s-Polynomial.C c : F[X]) = X-Polynomial.C b := by
    rw [← minpoly.eq_X_sub_C']
    exact minpoly.eq_of_irreducible_of_monic hirr
      (by simpa using he) (monic_X_pow_sub_C c hs.ne')
  have ha := congrArg (aeval z) hpoly
  simp only [map_sub,map_pow,aeval_X,aeval_C,hc,sub_self] at ha
  exact hout b (sub_eq_zero.mp ha.symm).symm

variable [FiniteDimensional F L] [Algebra.IsSeparable F L]

theorem row_slots (σ : L ≃ₐ[F] L) (heig : σ z = algebraMap F L (g : F)*z)
    (hz : z ≠ 0) (hg : orderOf g = s) (hs : 0 < s) (hc : z^s = algebraMap F L c)
    (hout : ∀ b : F,algebraMap F L b ≠ z)
    (hn : (finrank F L : F) ≠ 0) (hfull : s = finrank F L)
    (x : L) (hx : ∀ b : F, algebraMap F L b ≠ x) :
    ∃ u v : L, Identity F x z u v := by
  let M := minpoly F x
  let t := M.natDegree
  have hi := IsIntegral.of_finite F x
  have hM : M.Monic := minpoly.monic hi
  have ht : 0 < t := minpoly.natDegree_pos hi
  have hd : t * finrank F⟮x⟯ L = finrank F L := by
    unfold t M
    rw [← adjoin.finrank hi,finrank_mul_finrank]
  have hts : t ≤ s := hfull.symm ▸ Nat.le_of_dvd finrank_pos ⟨_, hd.symm⟩
  have ht0 : (t:F) ≠ 0 := by
    intro h
    apply hn
    rw [← hd,Nat.cast_mul,h,zero_mul]
  let U := Polynomial.C (t:F)⁻¹ * (X^(s-t)*derivative M)
  let V := X^(s-t)*M - (X^s-Polynomial.C c)
  have hu : U.natDegree < s := by
    apply lt_of_le_of_lt (natDegree_C_mul_le _ _)
    apply lt_of_le_of_lt natDegree_mul_le
    rw [natDegree_X_pow]
    have ht' : (derivative M).natDegree < t := natDegree_derivative_lt ht.ne'
    omega
  have hv : V.natDegree < s := by
    apply IsMonicOfDegree.natDegree_sub_lt hs.ne'
    · refine ⟨?_,(monic_X_pow _).mul hM⟩
      rw [natDegree_mul (monic_X_pow _).ne_zero hM.ne_zero,natDegree_X_pow]
      exact Nat.sub_add_cancel hts
    exact ⟨natDegree_X_pow_sub_C c,monic_X_pow_sub_C _ hs.ne'⟩
  obtain ⟨u,hU⟩ := prescribe σ heig hz hg hs hn hu
  obtain ⟨v,hV⟩ := prescribe σ heig hz hg hs hn hv
  refine ⟨u,v,?_⟩
  intro b
  apply mul_left_cancel₀ (base_denominator σ heig hz hg hs hc hout b)
  rw [mul_left_comm, mul_add,mul_one,← numerator_eval _ _ z s c b hc (hout b),
      ← numerator_eval _ _ z s c b hc (hout b),hU,hV]
  have ht'' : eval b (derivative M) = (t:F)*meanTrace F ((algebraMap F L b-x)⁻¹)*eval b M :=
    resolvent hn x b (hx b)
  simp only [V,U,eval_mul,eval_sub,eval_C,eval_X_pow,ht'']
  field_simp
  ring

end Turaudit.Trace
