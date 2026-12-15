import KWZ.FurediCount
import Mathlib.Algebra.IsPrimePow
import Mathlib.Tactic.Linarith

/-! # Evaluating the square construction on odd prime powers -/
namespace KWZ.Two
open SimpleGraph
noncomputable section
variable {m n q : ℕ} [NeZero m]

lemma at_power (hp : IsPrimePow q) (ho : Odd q) :
    ∃ N, 2*N = q * (q - 1) ∧ N * (q - 2) ≤ 2 * Family.ex m N := by
  classical
  obtain ⟨p,k,hpr,hk,rfl⟩ := (isPrimePow_nat_iff _).mp hp
  letI : Fact p.Prime := ⟨hpr⟩
  let E := GaloisField p k
  letI : Fintype E := Fintype.ofFinite _
  have he : Fintype.card E = p^k := by
    rw [← Nat.card_eq_fintype_card]
    exact GaloisField.card p k hk.ne'
  have h₂ : (2:E) ≠ 0 := by
    intro hh
    have hd := (CharP.cast_eq_zero_iff E p 2).mp (by simpa using hh)
    rcases (Nat.dvd_prime Nat.prime_two).mp hd with h|h
    · exact hpr.ne_one h
    · have h' : 2 ∣ p^k := h ▸ dvd_pow_self p hk.ne'
      exact (Nat.two_dvd_ne_zero.mpr (Nat.odd_iff.mp ho)) h'
  rw [← he]
  exact finite_lower h₂

theorem bound (hp : IsPrimePow q) (ho : Odd q) (hn : q^2 ≤ 2*n) :
    (q-2)^3 ≤ 4 * Family.ex m n := by
  obtain ⟨N,hN,h⟩ := at_power (m := m) hp ho
  have hle : q*(q-1) ≤ q^2 := by rw [sq];exact Nat.mul_le_mul_left _ (Nat.sub_le _ _)
  have hu : N ≤ n := by omega
  calc
    (q-2)^3 = (q-2)*(q-2)*(q-2) := by ring
    _ ≤ q*(q-1)*(q-2) := Nat.mul_le_mul_right _ (Nat.mul_le_mul (by omega) (by omega))
    _ = 2*(N*(q-2)) := by rw [← hN,mul_assoc]
    _ ≤ 2*(2*Family.ex m n) := Nat.mul_le_mul_left _
      (h.trans (Nat.mul_le_mul_left _ (Family.ex_mono m hu)))
    _ = _ := by ring

end
end KWZ.Two
