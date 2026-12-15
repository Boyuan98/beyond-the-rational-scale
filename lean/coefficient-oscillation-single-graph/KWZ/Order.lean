import KWZ.Arithmetic
import Mathlib.GroupTheory.PGroup

/-! A finite order test. It uses neither limits nor a choice of a nearest odd power. -/

namespace KWZ

theorem prime_power_card {K : Type*} [AddGroup K] [Finite K] {p : ℕ} [Fact p.Prime]
    (h : ∀ x : K, p • x = 0) : ∃ m : ℕ, Nat.card K = p^m := by
  have hp : IsPGroup p (Multiplicative K) := by
    intro x
    refine ⟨1, ?_⟩
    apply Multiplicative.toAdd.injective
    rw [toAdd_pow, pow_one, h]
    rfl
  obtain ⟨m,hm⟩ := hp.exists_card_eq
  exact ⟨m,(Nat.card_congr (Multiplicative.ofAdd (α := K))).trans hm⟩

lemma subgroup_prime_power_card {K : Type*} [AddGroup K] [Finite K] {p : ℕ}
    [Fact p.Prime] (J : AddSubgroup K) (h : ∀ x : K, p • x = 0) :
    ∃ a : ℕ, Nat.card J = p^a := by
  apply prime_power_card
  intro x
  apply Subtype.ext
  exact h x.val

theorem order_exclusion (k : ℕ) {K : Type*} [AddCommGroup K] [Finite K] (J : AddSubgroup K)
    (characteristic : (∀ x : K, 2 • x = 0) ∨ (∀ x : K, 3 • x = 0))
    (h1 : 2 * Nat.card K < Nat.card J ^ 2) (h2 : Nat.card J ^ 2 < 4 * Nat.card K)
    (h3 : trough k < Nat.card J ^ 2) (h4 : Nat.card J ^ 2 < 9 * trough k) : False := by
  rcases characteristic with hc | hc
  · obtain ⟨a,ha⟩ := prime_power_card hc
    obtain ⟨b,hb⟩ := subgroup_prime_power_card J hc
    rw [ha,hb,← pow_mul,← pow_succ'] at h1
    rw [ha,hb,← pow_mul,show 4 * 2^a = 2^(a+2) by rw [pow_add,mul_comm]; rfl] at h2
    have u := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp h1
    have v := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp h2
    omega
  · obtain ⟨b,hb⟩ := subgroup_prime_power_card J hc
    rw [hb,← pow_mul,mul_comm b 2,← trough_power] at h3 h4
    rw [← trough_succ] at h4
    have u := trough_strict.lt_iff_lt.mp h3
    have v := trough_strict.lt_iff_lt.mp h4
    omega

end KWZ
