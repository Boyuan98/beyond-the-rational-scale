module

public import Audit.LogDerivative

/-! From the pointwise trace identity to the visible extension degree.
Hypotheses still include the trace tests, the characteristic, the eigenvalue
divisibility and the size of the evaluation field. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Trace
open Polynomial Finset Module IntermediateField
open scoped IntermediateField

variable {F L : Type*} [Field F] [Field L] [Algebra F L] [Fintype F] [Fintype L]
variable [FiniteDimensional F L] [Algebra.IsSeparable F L]

def Identity (F : Type*) {L : Type*} [Field F] [Field L] [Algebra F L]
    (x z u v : L) : Prop :=
  ∀ b : F, meanTrace F ((algebraMap F L b - x)⁻¹) *
    (1 + meanTrace F (v / (algebraMap F L b - z))) =
    meanTrace F (u / (algebraMap F L b - z))

omit [Fintype L] in
theorem degree_from_trace {s : ℕ} {x z u v : L} {c : F}
    (hs : 0 < s) (hA : (finrank F L : F) ≠ 0)
    (hx : ∀ b : F, algebraMap F L b ≠ x) (hz : ∀ b : F, algebraMap F L b ≠ z)
    (hc : z^s = algebraMap F L c)
    (hcard : (minpoly F x).natDegree + s - 1 < Fintype.card F)
    (h : Identity F x z u v) :
    minpoly F x ∣ X^s - C c + numerator (meanTrace F) v z s ∧
    (minpoly F x).natDegree ≤ s := by
  have hsep : (minpoly F x).Separable := Algebra.IsSeparable.isSeparable F x
  refine interpolation hs (minpoly.natDegree_pos (IsIntegral.of_finite F x))
    hsep (numerator_degree (meanTrace F) u z hs)
    (numerator_degree (meanTrace F) v z hs) hcard ?_
  intro b
  simp only [eval_mul,eval_add,eval_sub,eval_C,eval_pow,eval_X,
    resolvent hA x b (hx b),numerator_eval _ _ z s c b hc (hz b)]
  linear_combination ((minpoly F x).natDegree : F) * eval b (minpoly F x) * (b^s-c) * h b

theorem sum_powers {h : ℕ} (hh : 2 ≤ h) (m : ℕ) :
    ∑ i ∈ range (m+1), h^i ≤ 2*h^m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ,pow_succ]
    nlinarith [Nat.mul_le_mul_left (h^m) hh]

theorem frobenius_returns (F : Type*) [Field F] [Fintype F] [Algebra F L]
    [FiniteDimensional F L] (x : L) : x ^ (Fintype.card F ^ (minpoly F x).natDegree) = x := by
  classical
  let E₀ := F⟮x⟯
  let : Fintype E₀ := Fintype.ofFinite _
  have hc : Fintype.card E₀ = Fintype.card F ^ (minpoly F x).natDegree := by
    rw [Module.card_eq_pow_finrank (K := F),adjoin.finrank (IsIntegral.of_finite F x)]
  have h := congrArg (algebraMap E₀ L) (FiniteField.pow_card (AdjoinSimple.gen F x))
  rw [map_pow,AdjoinSimple.algebraMap_gen] at h
  rwa [← hc]

theorem small_degree_count (F : Type*) [Field F] [Fintype F] [Algebra F L]
    [FiniteDimensional F L] (S : Finset L) (m : ℕ)
    (h : ∀ x ∈ S, (minpoly F x).natDegree ≤ m) :
    S.card ≤ 2 * Fintype.card F ^ m := by
  classical
  let W : ℕ → L[X] := fun i => X^(Fintype.card F^i) - X
  have hs : S ⊆ (range (m+1)).biUnion (fun i => (W i).roots.toFinset) := by
    intro x hx
    let t := (minpoly F x).natDegree
    have ht : 0 < t := minpoly.natDegree_pos (IsIntegral.of_finite F x)
    have hpow : 1 < Fintype.card F ^ t := one_lt_pow₀ Fintype.one_lt_card ht.ne'
    have hn : W t ≠ 0 := by
      intro he
      have hd : (W t).natDegree = Fintype.card F ^ t := natDegree_X_pow_sub_X hpow
      rw [he,natDegree_zero] at hd
      omega
    refine mem_biUnion.mpr ⟨t,mem_range.mpr (Nat.lt_succ_of_le (h x hx)),?_⟩
    rw [Multiset.mem_toFinset,mem_roots hn,IsRoot.def]
    simp only [W,t,eval_sub,eval_pow,eval_X,frobenius_returns F x,sub_self]
  apply le_trans (card_le_card hs)
  apply le_trans card_biUnion_le
  apply le_trans _ (sum_powers (show 2 ≤ Fintype.card F from Fintype.one_lt_card) m)
  apply Finset.sum_le_sum
  intro i _
  apply (Multiset.toFinset_card_le _).trans
  apply (Polynomial.card_roots' _).trans
  unfold W
  refine (natDegree_sub_le _ _).trans ?_
  rw [natDegree_X_pow,natDegree_X]
  exact max_le le_rfl (Nat.one_le_pow _ _ Fintype.card_pos)

/-- The denominator certificate works separately for each x. In particular the
pair (u,v) may depend on x, but must be chosen before ranging over b. -/
theorem full_degree {s : ℕ} {z : L} {c : F} {S : Finset L}
    (hs : 0 < s) (hdiv : s ∣ finrank F L) (hA : (finrank F L : F) ≠ 0)
    (hz : ∀ b : F, algebraMap F L b ≠ z) (hc : z^s = algebraMap F L c)
    (hcard : finrank F L + s - 1 < Fintype.card F)
    (hbig : 2 * Fintype.card F ^ (finrank F L / 2) < S.card)
    (h : ∀ x ∈ S, (∀ b : F, algebraMap F L b ≠ x) ∧ ∃ u v : L, Identity F x z u v) :
    s = finrank F L := by
  have ha : 0 < finrank F L := finrank_pos
  by_contra hne
  have hsmall : s ≤ finrank F L / 2 := by
    obtain ⟨l,hl⟩ := hdiv
    have hl' : 2 ≤ l := by
      rcases l with _|l
      · simp at hl; omega
      rcases l with _|l
      · simp at hl; omega
      omega
    apply (Nat.le_div_iff_mul_le (by decide : 0 < 2)).mpr
    exact (Nat.mul_le_mul_left s hl').trans hl.ge
  apply hbig.not_ge
  apply small_degree_count F S (finrank F L / 2)
  intro x hx
  obtain ⟨hn,u,v,hi⟩ := h x hx
  have hdeg : (minpoly F x).natDegree ≤ finrank F L := by
    have hd : (minpoly F x).natDegree ∣ finrank F L := by
      rw [← adjoin.finrank (IsIntegral.of_finite F x)]
      exact ⟨finrank F⟮x⟯ L,(finrank_mul_finrank F F⟮x⟯ L).symm⟩
    exact Nat.le_of_dvd ha hd
  exact (degree_from_trace hs hA hn hz hc (by omega) hi).2.trans hsmall

end Turaudit.Trace
