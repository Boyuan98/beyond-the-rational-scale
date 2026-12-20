module

public import Audit.LowEstimate

/-! Polynomial savings for a single fixed k. All constants hidden
in the colouring, the graph size and the length will be absorbed only
after k and its graph have been fixed. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.LossPower
open Real
variable {N e d D q P C R : ℝ}

structure Scale (N e d : ℝ) : Prop where
  one : 1 < N
  ep : 0 < e
  tiny : e ≤ 1/100
  room : 20*e ≤ d
  small : d ≤ 1/2
  large : 2080 ≤ N^e

theorem prod (hn : 1 < N) {x y z A B : ℝ} (hy : 0 ≤ y)
    (ha : x ≤ N^A) (hb : y ≤ N^B) (hc : A+B ≤ z) : x*y ≤ N^z := by
  have hp : 0 < N := lt_trans zero_lt_one hn
  apply le_trans (mul_le_mul ha hb hy (rpow_nonneg hp.le _))
  rw [← rpow_add hp]
  exact rpow_le_rpow_of_exponent_le hn.le hc

theorem cancel (hn : 1 < N) {x y z A B : ℝ} (hx : 0 ≤ x)
    (ha : x*y ≤ N^A) (hb : N^B ≤ y) (hc : A ≤ z+B) : x ≤ N^z := by
  have hp : 0 < N := lt_trans zero_lt_one hn
  apply (mul_le_mul_iff_left₀ (rpow_pos_of_pos hp B)).mp
  apply le_trans ((mul_le_mul_of_nonneg_left hb hx).trans ha)
  rw [← rpow_add hp]
  exact rpow_le_rpow_of_exponent_le hn.le hc

theorem raise (hn : 1 < N) {x z a : ℝ} (hx : 0 ≤ x)
    (ha : x ≤ N^a) (m : ℕ) (hb : a*m ≤ z) : x^m ≤ N^z := by
  have hp : 0 < N := lt_trans zero_lt_one hn
  apply le_trans (pow_le_pow_left₀ hx ha m)
  rw [← rpow_mul_natCast hp.le]
  exact rpow_le_rpow_of_exponent_le hn.le hb

theorem paths (s : Scale N e d) (hD : D ≤ N^(1+e)) (hP : P ≤ N^(4-d) + N^2*D)
    (hd : 0 ≤ D) : P ≤ N^(4-19*e) := by
  have h := prod s.one hd (x:=N^2) (A:=2) (z:=4-d) (by rw [rpow_two]) hD
    (by linarith [s.tiny,s.small])
  have hsum : P ≤ 2*N^(4-d) := by linarith
  exact hsum.trans (prod s.one (rpow_nonneg (zero_le_one.trans s.one.le) _)
    (le_trans (by norm_num : (2:ℝ) ≤ 2080) s.large) le_rfl (by linarith [s.room]))

theorem rest (s : Scale N e d) (hq : N^(1-2*e) ≤ q)
    (hR : (R*q^3)^2 ≤ N^(15+1/4+4*e)) : R ≤ N^(5-12*e) := by
  have hp : 0 < N := lt_trans zero_lt_one s.one
  have hl : N^((1-2*e)*6) ≤ q^6 := by
    rw [show (6:ℝ)=(6:ℕ) by norm_num,rpow_mul_natCast hp.le]
    exact pow_le_pow_left₀ (rpow_nonneg hp.le _) hq 6
  have hh : R^2*q^6 ≤ N^(15+1/4+4*e) := by
    rw [show R^2*q^6 = (R*q^3)^2 from by ring]
    exact hR
  have hu := cancel s.one (sq_nonneg R) hh hl (z:=2*(5-12*e)) (by linarith [s.tiny])
  rw [mul_comm (2:ℝ),rpow_mul hp.le,rpow_two] at hu
  exact le_of_sq_le_sq hu (rpow_nonneg hp.le _)

theorem combine (s : Scale N e d) (hd : 0 ≤ D) (hD : D ≤ N^(1+e))
    (hq : N^(1-2*e) ≤ q) (hP : P ≤ N^(4-d) + N^2*D)
    (hc : 0 ≤ C) (hC : C*q ≤ P) (hR : (R*q^3)^2 ≤ N^(15+1/4+4*e)) :
    160*(R+9*(P*D)+3*(C*D^2)) ≤ N^(5-11*e) := by
  have hu := paths s hD hP hd
  have hv := cancel s.one hc (hC.trans hu) hq (z:=3-17*e) (by linarith)
  have h₁ := prod s.one hd hu hD (z:=5-12*e) (by linarith [s.ep])
  have h₂ := prod s.one (sq_nonneg D) hv
    (raise s.one hd hD 2 (z:=2+2*e) (by norm_num;linarith)) (z:=5-12*e)
    (by linarith [s.ep])
  have h₃ := rest s hq hR
  apply le_trans _ (prod s.one (rpow_nonneg (zero_le_one.trans s.one.le) (5-12*e))
    s.large le_rfl (z:=5-11*e) (by linarith))
  linarith

end Turaudit.LossPower
