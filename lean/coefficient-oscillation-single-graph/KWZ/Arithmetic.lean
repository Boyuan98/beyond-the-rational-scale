import Mathlib.Data.Nat.Log
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-!
# Two geometric progressions, without real numbers
The one-sided obstruction allows overshoot on the even powers.
No statement in this file postulates that the obstruction is absent.
-/

namespace KWZ
open Filter

def peak (k : ℕ) := 3 * 9 ^ k
def trough (k : ℕ) := 9 ^ k

lemma peak_pos (k : ℕ) : 0 < peak k := by unfold peak; positivity
lemma trough_pos (k : ℕ) : 0 < trough k := by unfold trough; positivity

lemma peak_power (k : ℕ) : peak k = 3 ^ (2 * k + 1) := by
  rw [peak, pow_succ, pow_mul, mul_comm]
  rfl

lemma trough_power (k : ℕ) : trough k = 3 ^ (2 * k) := by
  rw [trough, pow_mul]
  rfl

lemma trough_succ (k : ℕ) : trough (k+1) = 9 * trough k := by
  simp [trough, pow_succ, mul_comm]

lemma peak_succ (k : ℕ) : peak (k+1) = 9 * peak k := by
  unfold peak
  rw [pow_succ]
  ring

lemma trough_strict : StrictMono trough := by
  apply strictMono_nat_of_lt_succ
  intro k
  rw [trough_succ]
  have := trough_pos k
  omega

lemma peak_strict : StrictMono peak := by
  apply strictMono_nat_of_lt_succ
  intro k
  rw [peak_succ]
  have := peak_pos k
  omega

def PeakBound (f : ℕ → ℕ) : Prop :=
  ∀ k, 3 * peak k * (peak k - 1)^2 ≤ 4 * f (peak k)^2

def Gap (f : ℕ → ℕ) : Prop :=
  ∃ d : ℕ, 0 < d ∧ ∃ K, ∀ k ≥ K,
    4 * d * f (trough k)^2 + (trough k)^3 ≤ 3 * d * (trough k)^3

/-- Even-order graphs can attain or exceed arbitrarily high near-peak thresholds. -/
def Obstruction (f : ℕ → ℕ) : Prop :=
  ∃ u : ℕ → ℕ, StrictMono u ∧ ∀ i,
    3 * (i+1) * (trough (u i))^3 <
      4 * (i+1) * f (trough (u i))^2 + (trough (u i))^3

theorem gap_iff_no_obstruction (f : ℕ → ℕ) : Gap f ↔ ¬ Obstruction f := by
  constructor
  · rintro ⟨d, hd, K, hg⟩ ⟨u, hu, hp⟩
    let i := K + d
    have hi : K ≤ u i := le_trans (Nat.le_add_right K d) (hu.id_le i)
    have hi' : d ≤ i+1 := by unfold i; omega
    let n := trough (u i)
    have a : 4 * d * f n ^ 2 + n ^ 3 ≤ 3 * d * n ^ 3 := hg _ hi
    have b : 3 * (i+1) * n ^ 3 < 4 * (i+1) * f n ^ 2 + n ^ 3 := hp i
    have c := Nat.mul_lt_mul_of_pos_left b hd
    have e := Nat.mul_le_mul_left (i+1) a
    have g := Nat.mul_le_mul_right (n^3) hi'
    nlinarith only [c, e, g]
  · intro h
    by_contra hng
    apply h
    refine extraction_forall_of_frequently (P := fun i k =>
      3 * (i+1) * (trough k)^3 < 4 * (i+1) * f (trough k)^2 + (trough k)^3) ?_
    intro i
    rw [frequently_atTop]
    intro K
    by_contra hg
    apply hng
    refine ⟨i+1, Nat.succ_pos _, K, ?_⟩
    intro k hk
    exact le_of_not_gt (fun he => hg ⟨k, hk, he⟩)

/-- Both the uniform separation and the scale estimates use only naturals. -/
def Separated (f : ℕ → ℕ) : Prop :=
  ∃ d : ℕ, 0 < d ∧ ∃ K, ∀ k ≥ K,
    6*d*(peak k)^3 ≤ 8*d*f (peak k)^2 + (peak k)^3 ∧
    8*d*f (trough k)^2 + 2*(trough k)^3 ≤ 6*d*(trough k)^3

def Scale (f : ℕ → ℕ) : Prop :=
  ∃ N, ∀ n ≥ N, n ^ 3 ≤ 4 * 9^3 * f n ^ 2 ∧ 4 * f n ^ 2 ≤ 3 * 9^3 * n ^ 3

private theorem peak_eps {n e d : ℕ} (hn : 0 < n) (hc : 12*d ≤ n)
    (he : 3*n*(n-1)^2 ≤ 4*e^2) :
    6*d*n^3 ≤ 8*d*e^2 + n^3 := by
  have h := Nat.mul_le_mul_left (2*d) he
  have hc' := Nat.mul_le_mul_right (n^2) hc
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  simp only [Nat.succ_eq_add_one, Nat.add_sub_cancel] at *
  nlinarith only [h, hc', Nat.zero_le (d*m), Nat.zero_le d]

theorem separated_of_gap {f : ℕ → ℕ} (hp : PeakBound f) (hg : Gap f) :
    Separated f := by
  obtain ⟨d,hd,K,h⟩ := hg
  refine ⟨d, hd, max K (12*d), ?_⟩
  intro k hk
  obtain ⟨hK,hk'⟩ := max_le_iff.mp hk
  exact ⟨peak_eps (peak_pos k) (hk'.trans (peak_strict.id_le k)) (hp k), by
    linarith only [h k hK]⟩

private lemma small_peak {f : ℕ → ℕ} (hp : PeakBound f) (k : ℕ) :
    (peak k)^3 ≤ 4*f (peak k)^2 := by
  apply le_trans _ (hp k)
  have h3 : 3 ≤ peak k := peak_strict.monotone (Nat.zero_le k)
  generalize peak k = n at *
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le h3
  rw [show 3+m-1 = 2+m by omega]
  nlinarith [Nat.zero_le (m^3), Nat.zero_le (m^2)]

private lemma bracket {s : ℕ → ℕ} (hm : StrictMono s)
    (hr : ∀ k, s (k+1) = 9 * s k) {n : ℕ} (hn : s 0 ≤ n) :
    ∃ k, s k ≤ n ∧ n < 9 * s k := by
  have h : ∃ j, n < s j := ⟨n+1, hm.id_le _⟩
  have hi := Nat.find_spec h
  cases hj : Nat.find h with
  | zero => rw [hj] at hi; omega
  | succ k =>
    refine ⟨k, le_of_not_gt (Nat.find_min h (show k < Nat.find h by omega)), ?_⟩
    rwa [hj, hr] at hi

theorem lower_all_of_peak {f : ℕ → ℕ} (hm : Monotone f) (hp : PeakBound f)
    (n : ℕ) (h1 : peak 0 ≤ n) : n^3 ≤ 4 * 9^3 * f n^2 := by
  obtain ⟨k,hk,hk'⟩ := bracket peak_strict peak_succ h1
  calc
    n^3 ≤ (9 * peak k)^3 := Nat.pow_le_pow_left hk'.le _
    _ = 9^3 * (peak k)^3 := mul_pow _ _ _
    _ ≤ 9^3 * (4 * (f (peak k))^2) := Nat.mul_le_mul_left _ (small_peak hp k)
    _ ≤ 9^3 * (4 * (f n)^2) := by gcongr; exact hm hk
    _ = _ := by ring

theorem scale_of_gap {f : ℕ → ℕ} (hm : Monotone f) (hp : PeakBound f) (hg : Gap f) :
    Scale f := by
  obtain ⟨d,hd,K,h⟩ := hg
  refine ⟨max (peak 0) (trough K), ?_⟩
  intro n hn
  obtain ⟨h1,h2⟩ := max_le_iff.mp hn
  constructor
  · exact lower_all_of_peak hm hp n h1
  · obtain ⟨k,hk,hk'⟩ := bracket trough_strict trough_succ
      ((trough_strict.monotone (Nat.zero_le K)).trans h2)
    rw [← trough_succ] at hk'
    have hnK := (trough_strict.le_iff_le).mp (h2.trans hk'.le)
    have hu : 4 * f (trough (k+1))^2 ≤ 3 * (trough (k+1))^3 := by
      apply Nat.le_of_mul_le_mul_left _ hd
      linarith only [h (k+1) hnK, Nat.zero_le ((trough (k+1))^3)]
    calc
      4 * f n ^ 2 ≤ 4 * f (trough (k+1)) ^ 2 := by gcongr; exact hm hk'.le
      _ ≤ 3 * (trough (k+1))^3 := hu
      _ ≤ 3 * (9 * n)^3 := by rw [trough_succ]; gcongr
      _ = _ := by ring

theorem arithmetic_interface {f : ℕ → ℕ} (hm : Monotone f) (hp : PeakBound f)
    (h : ¬ Obstruction f) : Scale f ∧ Separated f :=
  let hg := (gap_iff_no_obstruction f).mpr h
  ⟨scale_of_gap hm hp hg, separated_of_gap hp hg⟩

end KWZ
