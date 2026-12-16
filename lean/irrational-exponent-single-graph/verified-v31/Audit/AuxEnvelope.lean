module

public import Audit.Extension
public import Audit.OrdinaryPNT
public import Audit.Blocks

/-! Bounds for the alternative choice j=32·l. All displayed constants
depend only on k and the fixed characteristic cutoff. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Aux
open Real Filter
variable {l k r p₀ : ℕ}

theorem period_mult (k : ℕ) {i : ℕ} (hi : 0 < i) (a : ℕ) :
    period k (i+a) ≤ 6^a*period k i := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [← add_assoc,pow_succ',mul_assoc]
    exact (period_growth k (by omega : 0 < i+a)).2.trans (Nat.mul_le_mul_left _ ih)

theorem period_bound (k i : ℕ) : period k i ≤ 6^i*C k := by
  rcases i with _|i
  · simp [period,show t 0 = 0 from rfl]
  simpa only [Nat.add_comm 1 i,pow_succ,show period k 1 = C k * 2 from rfl] using
    (period_mult k (by decide : 0 < 1) i).trans
      (by rw [show period k 1=C k*2 from rfl];nlinarith [Nat.zero_le (6^i*C k)] :
        6^i*period k 1 ≤ 6^i*6*C k)

theorem choose_multiple {J : ℕ} (hk : 0 < k) (hJ : 0 < J) (x : ℝ)
    (hx : (period k (32*J) : ℝ) ≤ x) :
    ∃ l : ℕ, J ≤ l ∧ (period k (32*l) : ℝ) ≤ x ∧
      x < (6:ℝ)^32 * period k (32*l) := by
  have nex : ∃ i : ℕ, x < (period k (32*(J+i)) : ℝ) := by
    obtain ⟨i,hi⟩ := exists_nat_gt x
    exact ⟨i, hi.trans_le (by exact_mod_cast
      ((show i ≤ 32*(J+i) by omega).trans (period_ge hk _)))⟩
  let m := Nat.find nex
  have hm : x < (period k (32*(J+m)) : ℝ) := Nat.find_spec nex
  have hm0 : m ≠ 0 := by intro he; rw [he,add_zero] at hm; exact hm.not_ge hx
  obtain ⟨i,hi⟩ := Nat.exists_eq_succ_of_ne_zero hm0
  have hi' : i < Nat.find nex := by change i < m; omega
  have hle : (period k (32*(J+i)) : ℝ) ≤ x := le_of_not_gt (Nat.find_min nex hi')
  rw [hi,Nat.succ_eq_add_one i,← Nat.add_assoc,mul_add _ _ 1,mul_one] at hm
  refine ⟨J+i,by omega,hle,hm.trans_le ?_⟩
  exact_mod_cast period_mult k (by omega : 0 < 32*(J+i)) 32

def base (k p₀ : ℕ) := 6^32*C k + 2 + k + coeff k + p₀ + C k
def scale (k p₀ : ℕ) : ℝ := 2*k*((C k).totient:ℝ) + 30*base k p₀

theorem base_pos (k p₀ : ℕ) : 2 ≤ base k p₀ := by unfold base;omega

theorem scale_pos (k p₀ : ℕ) : 0 < scale k p₀ := by
  have h : 0 < base k p₀ := (by decide : 0 < 2).trans_le (base_pos _ _)
  unfold scale
  positivity

theorem envelope (hk : 119 ≤ k) (hl : 0 < l)
    (hb : r*l^3 ≤ (C k).totient * period k (32*l)) (p₀ : ℕ) :
    let s := period k (32*l)
    let B := r*width k (32*l)
    let Z := base k p₀ ^ l
    s ≤ Z ∧ r ≤ Z^2 ∧ B ≤ Z^5 ∧ cutoff k p₀ (s*r) ≤ Z^30 := by
  let Z := base k p₀ ^ l
  let s := period k (32*l)
  have hZ : base k p₀ ≤ Z := Nat.le_self_pow hl.ne' _
  have h2 : 2 ≤ Z := (base_pos _ _).trans hZ
  have hk' : k ≤ Z := (by unfold base;omega : k ≤ base k p₀).trans hZ
  have hc : coeff k ≤ Z := (by unfold base;omega : coeff k ≤ base k p₀).trans hZ
  have hp : p₀ ≤ Z := (by unfold base;omega : p₀ ≤ base k p₀).trans hZ
  have hC : C k ≤ Z := (by unfold base;omega : C k ≤ base k p₀).trans hZ
  have hs : s ≤ Z := by
    apply (period_bound k (32*l)).trans
    calc
      _ = (6^32)^l*C k := by rw [pow_mul]
      _ ≤ (6^32)^l*(C k)^l := Nat.mul_le_mul_left _ (Nat.le_self_pow hl.ne' _)
      _ = (6^32*C k)^l := by rw [mul_pow]
      _ ≤ _ := Nat.pow_le_pow_left (by unfold base;omega) _
  have hrr : r ≤ Z^2 := by
    rw [sq]
    exact (Nat.le_mul_of_pos_right r (by positivity : 0 < l^3)).trans
      (hb.trans (Nat.mul_le_mul ((Nat.totient_le _).trans hC) hs))
  have hB : r*width k (32*l) ≤ Z^5 := by
    have hw := (width_bounds hk (show 0 < 32*l by omega)).2
    apply (Nat.mul_le_mul hrr (hw.trans (Nat.mul_le_mul (Nat.mul_le_mul h2 hk') hs))).trans
    exact le_of_eq (by ring)
  have hsr : s*r ≤ Z^3 := (Nat.mul_le_mul hs hrr).trans (le_of_eq (by ring))
  have htop : cutoff k p₀ (s*r) ≤ Z^30 := by
    unfold cutoff
    apply max_le (hp.trans (Nat.le_self_pow (by decide) _))
    apply max_le
    · exact (Nat.pow_le_pow_left hsr 10).trans (le_of_eq (by rw [← pow_mul]))
    · calc
        _ ≤ Z*(Z^3)^2 := Nat.mul_le_mul hc (Nat.pow_le_pow_left hsr 2)
        _ = Z^7 := by ring
        _ ≤ _ := Nat.pow_le_pow_right (by omega) (by decide)
  exact ⟨hs,hrr,hB,htop⟩

theorem env_exp (k p₀ l : ℕ) :
    (((base k p₀ ^ l)^30:ℕ):ℝ) ≤ exp (scale k p₀*l) := by
  let a := (base k p₀:ℝ)
  have ha : 0 ≤ a := Nat.cast_nonneg _
  have h : a ≤ exp a := by linarith [add_one_le_exp a]
  rw [Nat.cast_pow,Nat.cast_pow]
  calc
    _ ≤ (exp a ^ l)^30 := pow_le_pow_left₀ (pow_nonneg ha _) (pow_le_pow_left₀ ha h _) _
    _ = exp (30*(a*l)) := by
      rw [← exp_nat_mul,← exp_nat_mul]
      congr 1
      push_cast
      ring
    _ ≤ _ := by
      apply exp_le_exp.mpr
      rw [← mul_assoc]
      apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
      exact le_add_of_nonneg_left (by positivity)

end Turaudit.Aux
