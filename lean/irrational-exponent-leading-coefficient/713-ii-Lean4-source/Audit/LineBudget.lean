module

public import Audit.Blocks

/-! Exact arithmetic for §4.3. The parameter a is #H. It may be a prime
or a higher prime power. No asymptotic can conceal dependence on j. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Affine
open Real

def q (k j a : ℕ) := (a ^ period k j)^k
def stars (k j a : ℕ) := (a ^ period k j)^(k-117-1)
def inputs (k j a : ℕ) := a ^ (period k j - d j)
def lines (k j a : ℕ) :=
  (q k j a - a ^ period k j) * stars k j a * (inputs k j a - 1)

variable {k j a : ℕ}

theorem exact_size (hk : 119 ≤ k) (hj : 0 < j) (a : ℕ) :
    size k j a = q k j a*stars k j a*inputs k j a := by
  have hd : d j < period k j := (approx_bounds (k:=k) (by omega) hj).2.1
  have hw : d j < period k j*(2*k-117) := by
    have := width_pos hk hj
    unfold width at this
    omega
  unfold size q stars inputs width
  rw [← pow_mul,← pow_mul,← pow_add,← pow_add]
  congr 1
  rw [Nat.mul_sub_left_distrib,Nat.mul_sub_left_distrib,Nat.mul_sub_left_distrib _ k,
    Nat.mul_one,show period k j*(2*k)=2*(period k j*k) by ring]
  have hh := Nat.mul_le_mul_left (period k j) hk
  rw [mul_comm _ 119] at hh
  omega

theorem line_count (hk : 119 ≤ k) (hj : 0 < j) (ha : 2 ≤ a) :
    lines k j a ≤ size k j a ∧ size k j a ≤ 4*lines k j a := by
  have hd : d j < period k j := (approx_bounds (k:=k) (by omega) hj).2.1
  let m := a ^ period k j
  have hm : 2 ≤ m := ha.trans (Nat.le_self_pow (by omega) _)
  have hq : 2*m ≤ q k j a :=
    (Nat.mul_le_mul_right _ hm).trans ((sq m).symm.le.trans
      (Nat.pow_le_pow_right (by omega) (by omega)))
  have hi : 2 ≤ inputs k j a := ha.trans (Nat.le_self_pow (by omega) _)
  rw [exact_size hk hj]
  change (q k j a-m)*stars k j a*(inputs k j a-1) ≤ _ ∧
    _ ≤ 4*((q k j a-m)*stars k j a*(inputs k j a-1))
  constructor
  · exact Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.sub_le _ _)) (Nat.sub_le _ _)
  calc
    _ ≤ 2*(q k j a-m)*stars k j a*(2*(inputs k j a-1)) :=
      Nat.mul_le_mul (Nat.mul_le_mul_right _ (by omega)) (by omega)
    _ = _ := by ring

theorem mixing_margin (hk : 240 ≤ k) (hj : 0 < j) (ha : 2 ≤ a) :
    16 * q k j a^3 ≤ size k j a^2 := by
  have hd : d j < period k j := (approx_bounds (k:=k) (by omega) hj).2.1
  have hp : 0 < period k j := by omega
  have hq := Nat.mul_le_mul_right (period k j) hk
  have he : 4 + period k j*(k*3) ≤ width k j*2 := by
    have hw := width_pos (by omega : 119 ≤ k) hj
    unfold width at hw ⊢
    rw [Nat.mul_sub_left_distrib,show period k j*(2*k)=2*(k*period k j) by ring,
      show period k j*(k*3)=3*(k*period k j) by ring]
    omega
  have hs : 16 ≤ a^4 := Nat.pow_le_pow_left ha 4
  unfold size q
  rw [← pow_mul,← pow_mul,← pow_mul]
  apply (Nat.mul_le_mul_right _ hs).trans
  rw [← pow_add]
  exact Nat.pow_le_pow_right (by omega) he

theorem exact_power (hk : 119 ≤ k) (hj : 0 < j) (ha : 0 < a) :
    (size k j a:ℝ)^alphaJ k j = (size k j a:ℝ)^2/q k j a := by
  have hm : (0:ℝ) < size k j a := by exact_mod_cast pow_pos ha (width k j)
  have hp := (approx_bounds (k:=k) (by omega) hj)
  have hd := (den_bounds hk hp.2.2.1 hp.2.2.2).1
  have hd' : 0 < den k (approx k j) := (Nat.cast_nonneg k).trans_lt hd
  have hq : (0:ℝ) < q k j a := by unfold q;positivity
  apply Real.log_injOn_pos (rpow_pos_of_pos hm _) (by exact div_pos (pow_pos hm 2) hq)
  rw [log_rpow hm,log_div (by positivity) hq.ne', log_pow,block_log,width_cast hk hj]
  unfold q alphaJ exponent
  rw [Nat.cast_pow,Nat.cast_pow,log_pow,log_pow]
  push_cast
  field_simp

end Turaudit.Affine
