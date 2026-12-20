module

public import Audit.Pell
public import Mathlib.Data.Nat.Totient
public import Mathlib.FieldTheory.Finite.Basic

/-! Alternative analytic route. The supplementary field-degree parameter
will make the congruence automatic for ALL sufficiently large primes. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Aux
open Nat

theorem pell_add (m n : ℕ) :
    d (m+n) = d m*d n + 2*t m*t n ∧ t (m+n) = d m*t n+t m*d n := by
  induction n with
  | zero => simp [show d 0 = 1 from rfl,show t 0 = 0 from rfl]
  | succ n ih =>
    rw [← add_assoc,d_step (m+n),t_step (m+n),ih.1,ih.2,d_step n,t_step n]
    constructor <;> ring

theorem doubling (m : ℕ) :
    d (2*m) + 1 = 2*(d m)^2 ∧ t (2*m) = 2*t m*d m := by
  rw [two_mul m,(pell_add m m).1,(pell_add m m).2]
  constructor
  · nlinarith [pell_norm m]
  · ring

theorem d_gap {i m : ℕ} (h : i < m) : 2*d i < d m := by
  have hm : Monotone d := monotone_nat_of_le_succ (fun j => by rw [d_step];omega)
  have hi : 1 ≤ d i := (pell_growth i).1
  exact lt_of_lt_of_le (b := d (i+1)) (by rw [d_step];omega) (hm h)

theorem coprime_d (n : ℕ) : (2*t n).Coprime (d n) := by
  apply Nat.coprime_of_dvd'
  intro q _ ha hb
  have h1 : q ∣ (d n)^2 := dvd_pow hb (by decide : (2:ℕ) ≠ 0)
  have h2 : q ∣ 2 * (t n)^2 := by
    rw [sq,← mul_assoc]
    exact dvd_mul_of_dvd_left ha _
  rw [pell_norm] at h1
  exact (Nat.dvd_add_right h2).mp h1

theorem pell_cast {R : Type*} [CommRing R] (z : R) (hz : z^2 = 2) (i : ℕ) :
    (3+2*z)^i = (d i:R)+(t i:R)*z := by
  induction i with
  | zero => simp [show d 0 = 1 from rfl,show t 0 = 0 from rfl]
  | succ i ih =>
    rw [d_step,t_step,pow_succ,ih]
    push_cast
    linear_combination 2*(t i:R)*hz

/-- The least nonnegative exponent taking w to −1 determines its full order.
This works even for a composite modulus. -/
theorem order_twice {R : Type*} [Ring R] {w : R} {m : ℕ} (hm : 0 < m)
    (h : w^m = -1) (hmin : ∀ i : ℕ, i < m → w^i ≠ -1) : orderOf w = 2*m := by
  have hp : w^(2*m) = 1 := by rw [mul_comm,pow_mul,h,neg_sq,one_pow]
  have hd := orderOf_dvd_of_pow_eq_one hp
  have ho : 0 < orderOf w := Nat.pos_of_ne_zero (by
    intro he
    rw [he,zero_dvd_iff] at hd
    omega)
  have hle := Nat.le_of_dvd (by omega : 0 < 2*m) hd
  by_contra hne
  obtain ⟨r,hr⟩ := hd
  have hr2 : 2 ≤ r := by
    rcases r with _|r
    · rw [mul_zero] at hr;omega
    rcases r with _|r
    · simp only [zero_add,mul_one] at hr;omega
    omega
  have hom : orderOf w ≤ m := by nlinarith
  apply hmin (m-orderOf w) (by omega)
  have he : w^m = w^(m-orderOf w) := by
    calc
      _ = w^(m-orderOf w+orderOf w) := by rw [Nat.sub_add_cancel hom]
      _ = _ := by rw [pow_add,pow_orderOf_eq_one,mul_one]
  exact he.symm.trans h

/-- In Z/(d_m) the element 2 has an explicit square root for even m.
The square of 3+2√2 has order 2m. -/
theorem totient_factor {m : ℕ} (hm : 0 < m) (he : Even m) : 2*m ∣ (d m).totient := by
  obtain ⟨a,ha⟩ := he
  have heq : m = 2*a := by omega
  let R := ZMod (d m)
  let z : R := 2*(d a : R)
  have hz : z^2 = 2 := by
    have hh : (d m : R) + 1 = 2*(d a:R)^2 := by
      have hn := congrArg (Nat.cast (R:=R))
        (show d m+1=2*(d a)^2 by rw [heq,(doubling a).1])
      push_cast at hn
      exact hn
    have h0 : (d m : R) = 0 := ZMod.natCast_self _
    unfold z
    rw [h0] at hh
    linear_combination -2*hh
  let u : R := 3+2*z
  let v : R := 3+2*(-z)
  have huv : u*v=1 := by
    unfold u v
    linear_combination -4*hz
  let w := u^2
  have hiff : ∀ i, w^i = -1 ↔ d m ∣ 2*d i := by
    intro i
    have hs : u^i+v^i = 2*(d i:R) := by
      unfold u v
      rw [pell_cast z hz,pell_cast (-z) (by rw [neg_sq,hz])]
      ring
    have hpow : u^i*v^i=1 := by rw [← mul_pow,huv,one_pow]
    have he : w^i+1 = u^i*(2*(d i:R)) := by
      unfold w
      rw [← pow_mul,mul_comm 2 i,pow_mul,← hs,mul_add,hpow,sq]
    have he0 : d m ∣ 2*d i ↔ 2*(d i:R) = 0 := by
      simpa only [Nat.cast_mul,Nat.cast_ofNat] using
        (CharP.cast_eq_zero_iff R (d m) (2*d i)).symm
    rw [he0,← add_eq_zero_iff_eq_neg,he]
    constructor
    · intro h
      have hl := congrArg (fun a => v^i*a) h
      simpa only [← mul_assoc,mul_comm (v^i) (u^i),hpow,one_mul,mul_zero] using hl
    · intro h;rw [h,mul_zero]
  have hm' := (hiff m).mpr (dvd_mul_left _ _)
  have hmin : ∀ i, i < m → w^i ≠ -1 := by
    intro i hi hi'
    exact (not_le_of_gt (d_gap hi)) (Nat.le_of_dvd
      (Nat.mul_pos (by decide) (pell_growth i).1) ((hiff i).mp hi'))
  have hw := order_twice hm hm' hmin
  have hD : 0 < d m := (pell_growth m).1
  let : NeZero (d m) := ⟨hD.ne'⟩
  let W : (ZMod (d m))ˣ := ⟨w,v^2,by unfold w;rw [← mul_pow,huv,one_pow],
    by unfold w;rw [mul_comm,← mul_pow,huv,one_pow]⟩
  have heuler : w^((d m).totient) = 1 := by
    have hunit := congrArg Units.val (ZMod.pow_totient W)
    simpa only [Units.val_pow_eq_pow_val,Units.val_one] using hunit
  rw [← hw]
  exact orderOf_dvd_of_pow_eq_one heuler

end Turaudit.Aux
