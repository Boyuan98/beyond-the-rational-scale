module

public import Audit.Subfield
public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.Algebra.Polynomial.Splits

/-! §5.2: every degree ≤ d polynomial splits over a single extension
of degree d!. No separability or irreducibility of the image of a
presentation under an assignment is used. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Select
open Polynomial Module
open scoped Classical
variable {R E : Type*} [Field R] [Fintype R] [Field E] [Fintype E]
  [Algebra R E] {d : ℕ}

theorem split_irreducible (hE : finrank R E = d.factorial) {P : R[X]}
    (hir : Irreducible P) (hdeg : P.natDegree ≤ d) :
    (P.map (algebraMap R E)).Splits := by
  let K := AdjoinRoot P
  let : Fact (Irreducible P) := ⟨hir⟩
  let : Module.Finite R K := (AdjoinRoot.powerBasis hir.ne_zero).finite
  let : Finite K := Module.finite_of_finite R
  let : Fintype K := Fintype.ofFinite K
  obtain ⟨i,hi⟩ := Nat.dvd_factorial hir.natDegree_pos hdeg
  have hcard : Fintype.card E = Fintype.card K^i := by
    rw [Module.card_eq_pow_finrank (K:=R) (V:=E),hE,hi,pow_mul,
      Module.card_eq_pow_finrank (K:=R) (V:=K),
      (AdjoinRoot.powerBasis hir.ne_zero).finrank,AdjoinRoot.powerBasis_dim]
  have hd : P ∣ X^Fintype.card E-X := by
    rw [← AdjoinRoot.mk_eq_zero,map_sub,map_pow,hcard,FiniteField.pow_card_pow,sub_self]
  have hs : (X^Fintype.card E-X : E[X]).Splits := by
    rw [splits_iff_card_roots,FiniteField.roots_X_pow_card_sub_X,
      natDegree_X_pow_sub_X Fintype.one_lt_card]
    simp
  apply hs.of_dvd (X_pow_sub_X_ne_zero Fintype.one_lt_card)
  simpa using Polynomial.map_dvd (algebraMap R E) hd

theorem factorial_split (hE : finrank R E = d.factorial) {P : R[X]}
    (hdeg : P.natDegree ≤ d) : (P.map (algebraMap R E)).Splits := by
  induction P using WfDvdMonoid.induction_on_irreducible with
  | zero => rw [Polynomial.map_zero];exact Splits.zero
  | unit u hu =>
    rw [eq_C_of_natDegree_eq_zero (natDegree_eq_zero_of_isUnit hu),map_C]
    exact Splits.C _
  | mul a i ha hi ih =>
    rw [natDegree_mul hi.ne_zero ha] at hdeg
    rw [Polynomial.map_mul]
    exact (split_irreducible hE hi (by omega)).mul (ih (by omega))

end Turaudit.Select
