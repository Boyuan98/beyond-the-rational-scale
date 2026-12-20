module

public import Audit.Separation
public import Audit.Pell
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! Converting density and the three code coordinates into the field-size
and degree hypotheses needed in the trace argument. A 3/4 power already
suffices for this part, hence also the 9/10 in the manuscript. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Trace
open Finset Real Module
open scoped Classical

theorem density {m x : ℕ} (hm : 1 ≤ m) (hx : (m:ℝ)^(9/10:ℝ) ≤ x) :
    m^3 ≤ x^4 := by
  have hm' : (1:ℝ) ≤ m := by exact_mod_cast hm
  have hle : (m:ℝ)^(3/4:ℝ) ≤ x :=
    (rpow_le_rpow_of_exponent_le hm' (by norm_num : (3:ℝ)/4 ≤ 9/10)).trans hx
  have hb := pow_le_pow_left₀ (by positivity) hle 4
  rw [← rpow_mul_natCast (Nat.cast_nonneg m), show (3:ℝ)/4*↑(4:ℕ) = ↑(3:ℕ) by norm_num,
    rpow_natCast] at hb
  exact_mod_cast hb

theorem many {h A x : ℕ} (hA : 0 < A) (hh : 4096 < h)
    (hd : (h^A)^3 ≤ x^4) : 2*h^(A/2) < x := by
  have hp : 16 < h^A := lt_of_lt_of_le (by omega : 16 < h)
    (Nat.le_self_pow hA.ne' h)
  apply (Nat.pow_lt_pow_iff_left (by decide : 4 ≠ 0)).mp
  apply lt_of_lt_of_le _ hd
  rw [mul_pow]
  have hle : (h^(A/2))^4 ≤ (h^A)^2 := by
    rw [← pow_mul,← pow_mul]
    exact Nat.pow_le_pow_right (by omega) (by omega)
  calc
    _ ≤ 2^4*(h^A)^2 := Nat.mul_le_mul_left _ hle
    _ < h^A*(h^A)^2 := Nat.mul_lt_mul_of_pos_right hp (by positivity)
    _ = _ := by ring

variable {F L : Type*} [Field F] [Fintype F] [Field L] [Algebra F L]
  [FiniteDimensional F L] [Fintype L] {S : Finset L}

def SeparatedCode (T : L →ₗ[F] F) (S : Finset L) : Prop :=
  ∃ W : Fin 3 → Finset L, (∀ i, ∀ x ∈ W i, ∀ y ∈ W i, x ≠ y → T ((y-x)^2) ≠ 0) ∧
    Nonempty (S ↪ ((i : Fin 3) → W i))

omit [Fintype L] in
theorem three_slots (T : L →ₗ[F] F) (hc : SeparatedCode T S) :
    S.card ≤ (2^(finrank F L + Fintype.card F))^3 := by
  obtain ⟨W,hsep,⟨f⟩⟩ := hc
  have hs := Fintype.card_le_of_embedding f
  rw [Fintype.card_coe,Fintype.card_pi] at hs
  apply hs.trans
  calc
    _ ≤ ∏ _ : Fin 3, 2^(finrank F L + Fintype.card F) := by
      apply prod_le_prod
      intro i _
      rw [Fintype.card_coe]
      exact separated_card T _ (hsep i)
    _ = _ := by simp

theorem evaluation_input (T : L →ₗ[F] F) (hc : SeparatedCode T S)
    (hsize : 4096 < Fintype.card F) (hd : (Fintype.card L:ℝ)^(9/10:ℝ) ≤ S.card) :
    2*finrank F L < Fintype.card F ∧
      2*Fintype.card F^(finrank F L/2) < S.card := by
  have h := density Fintype.card_pos hd
  rw [Module.card_eq_pow_finrank (K:=F)] at h
  have hA : 0 < finrank F L := finrank_pos
  refine ⟨?_,many hA hsize h⟩
  have hu := h.trans (Nat.pow_le_pow_left (three_slots T hc) 4)
  rw [← pow_mul _ 3 4,show 3*4=4*3 by decide,pow_mul] at hu
  exact enough_evaluations hA hsize ((Nat.pow_le_pow_iff_left (by decide : 3≠0)).mp hu) le_rfl

theorem prime_le_card (F : Type*) [Field F] [Fintype F] {p : ℕ} [CharP F p]
    (hp : 0 < p) : p ≤ Fintype.card F := by
  let : NeZero p := ⟨hp.ne'⟩
  simpa only [ZMod.card] using Fintype.card_le_of_injective _
    (ZMod.castHom_injective (n:=p) F)

theorem field_large (F : Type*) [Field F] [Fintype F] {p s k : ℕ} [CharP F p]
    (hk : 0 < k) (hs : 0 < s) (hp : (10*(C k)^2+10)*s^2 ≤ p) :
    4096 < Fintype.card F := by
  have hC : 10000 ≤ C k := by unfold C; omega
  have hm := Nat.mul_le_mul (show 4097 ≤ 10*(C k)^2+10 by nlinarith)
    (Nat.one_le_pow 2 s hs)
  rw [mul_one] at hm
  exact (hm.trans hp).trans (prime_le_card F (by omega : 0 < p))

end Turaudit.Trace
