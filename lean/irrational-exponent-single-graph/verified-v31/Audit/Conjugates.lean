module

public import Audit.RecoverDegree
public import Audit.Reading

/-! A nonzero eigenvector with eigenvalue of order s has s distinct
conjugates. This proves the binomial minimal polynomial and its irreducibility
without assuming that the operator is split on the whole extension. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Trace
open Polynomial Finset Module
open scoped Classical
variable {F L : Type*} [Field F] [Field L] [Algebra F L]
variable {g : Fˣ} {z : L} {s : ℕ} {c : F}

theorem orbit_distinct (hz : z ≠ 0) (hg : orderOf g = s) :
    Function.Injective (fun i : Fin s => algebraMap F L (↑(g^i.val) : F)*z) := by
  intro i j h
  have h1 : g^i.val = g^j.val :=
    Units.ext ((algebraMap F L).injective (mul_right_cancel₀ hz h))
  have he := pow_eq_pow_iff_modEq.mp h1
  rw [hg] at he
  apply Fin.ext
  simpa only [Nat.ModEq,Nat.mod_eq_of_lt i.isLt,Nat.mod_eq_of_lt j.isLt] using he

theorem orbit_roots (σ : L ≃ₐ[F] L) (heig : σ z = algebraMap F L (g : F)*z)
    (i : ℕ) : aeval (algebraMap F L (↑(g^i) : F)*z) (minpoly F z) = 0 := by
  induction i with
  | zero => simp
  | succ i ih =>
    have hstep : algebraMap F L (↑(g^(i+1)) : F)*z =
        σ (algebraMap F L (↑(g^i) : F)*z) := by
      rw [map_mul,σ.commutes,heig,pow_succ,Units.val_mul,map_mul,mul_assoc]
    rw [hstep,aeval_algHom_apply,ih,map_zero]

theorem binomial_minpoly (σ : L ≃ₐ[F] L) (heig : σ z = algebraMap F L (g : F)*z)
    (hz : z ≠ 0) (hs : 0 < s) (hg : orderOf g = s) (hc : z^s = algebraMap F L c) :
    minpoly F z = X^s - Polynomial.C c ∧ Irreducible (X^s - Polynomial.C c) := by
  have hmon := monic_X_pow_sub_C c hs.ne'
  have hroot : aeval z (X^s - Polynomial.C c : F[X]) = 0 := by simp [hc]
  have hint : IsIntegral F z := ⟨_,hmon,hroot⟩
  let P := (minpoly F z).map (algebraMap F L)
  have h0 : P ≠ 0 := ((minpoly.monic hint).map _).ne_zero
  let A := univ.image (fun i : Fin s => algebraMap F L (↑(g^i.val) : F)*z)
  have ha : A.card = s := by
    unfold A
    rw [card_image_of_injective _ (orbit_distinct hz hg),card_univ,Fintype.card_fin]
  have hab : A ⊆ P.roots.toFinset := by
    intro x hx
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    rw [Multiset.mem_toFinset,mem_roots h0,IsRoot.def]
    unfold P
    rw [eval_map,← aeval_def]
    exact orbit_roots σ heig i
  have hx : s ≤ (minpoly F z).natDegree := by
    rw [← ha]
    exact (card_le_card hab).trans ((Multiset.toFinset_card_le _).trans
      ((Polynomial.card_roots' P).trans (natDegree_map_le)))
  have heq := eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hint) hmon
    (minpoly.dvd F z hroot) (by rw [natDegree_X_pow_sub_C]; exact hx)
  exact ⟨heq.symm,heq.symm ▸ minpoly.irreducible hint⟩

end Turaudit.Trace
