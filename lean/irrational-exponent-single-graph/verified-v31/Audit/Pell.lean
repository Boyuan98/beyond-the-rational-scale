module

public import Audit.Arithmetic
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.GCongr

/-! Norm, integer lifting and scale selection. Index zero is the identity (1,0). -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit

def pell : ℕ → ℕ × ℕ
  | 0 => (1,0)
  | j+1 => let x := pell j; (3*x.1 + 4*x.2, 2*x.1 + 3*x.2)

def d (j : ℕ) := (pell j).1
def t (j : ℕ) := (pell j).2
def period (k j : ℕ) := C k * t j
def approx (k j : ℕ) : ℝ := (d j : ℝ) / (period k j : ℝ)
def alphaJ (k j : ℕ) := exponent k (approx k j)

theorem d_step (j : ℕ) : d (j+1) = 3*d j + 4*t j := rfl
theorem t_step (j : ℕ) : t (j+1) = 2*d j + 3*t j := rfl

theorem pell_pow (j : ℕ) :
    (d j : ℝ) + t j * Real.sqrt 2 = (3 + 2 * Real.sqrt 2)^j := by
  induction j with
  | zero => simp [d,t,pell]
  | succ j ih =>
    rw [d_step,t_step,pow_succ,← ih]
    push_cast
    have h := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
    linear_combination -2 * (t j : ℝ) * h

theorem pell_norm (j : ℕ) : d j ^ 2 = 2 * t j ^ 2 + 1 := by
  induction j with
  | zero => decide
  | succ j ih =>
    rw [d_step,t_step]
    calc
      _ = 2 * (2 * d j + 3 * t j) ^ 2 + 1 :=
        by nlinarith [ih]

theorem scaled_norm (k j : ℕ) :
    C k ^ 2 * d j ^ 2 = 2 * period k j ^ 2 + C k ^ 2 := by
  rw [pell_norm]
  unfold period
  ring

theorem pell_growth (j : ℕ) : 1 ≤ d j ∧ j ≤ t j ∧ 2*d (j+1) ≤ 3*t (j+1) := by
  induction j with
  | zero => decide
  | succ j ih =>
    rw [d_step (j+1), t_step (j+1), d_step, t_step]
    omega

theorem period_ge {k : ℕ} (hk : 0 < k) (j : ℕ) : j ≤ period k j :=
  (pell_growth j).2.1.trans (Nat.le_mul_of_pos_left _ (C_pos hk))

theorem period_growth (k : ℕ) {j : ℕ} (hj : 0 < j) :
    3 * period k j ≤ period k (j+1) ∧ period k (j+1) ≤ 6 * period k j := by
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
  have h := (pell_growth i).2.2
  unfold period
  rw [Nat.succ_eq_add_one i, t_step (i+1), mul_left_comm 3, mul_left_comm 6]
  exact ⟨Nat.mul_le_mul_left _ (by omega), Nat.mul_le_mul_left _ (by omega)⟩

theorem approx_bounds {k j : ℕ} (hk : 0 < k) (hj : 0 < j) :
    0 < d j ∧ d j < period k j ∧ 0 < approx k j ∧ approx k j < 1 := by
  have hd : 0 < d j := (pell_growth j).1
  have ht := hj.trans_le (pell_growth j).2.1
  have hd' : 2*d j ≤ 3*t j := by
    obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
    exact (pell_growth i).2.2
  have hC : 3 ≤ C k := by unfold C; omega
  have h : d j < period k j :=
    lt_of_lt_of_le (by omega : d j < 3 * t j) (Nat.mul_le_mul_right _ hC)
  have hp := hd.trans h
  refine ⟨hd,h,div_pos (by exact_mod_cast hd) (by exact_mod_cast hp),
    (div_lt_one (by exact_mod_cast hp : 0 < (period k j : ℝ))).2 (by exact_mod_cast h)⟩

theorem lift_norm {c d₀ s p : ℕ} (hd : d₀ < s)
    (hp : (10*c^2+10)*s^2 ≤ p)
    (hcong : c^2 * d₀^2 ≡ 2 * s^2 + c^2 [MOD p]) :
    c^2 * d₀^2 = 2 * s^2 + c^2 := by
  have hs : 1 ≤ s^2 := Nat.one_le_pow 2 _ (by omega)
  have h1 : c^2 * d₀^2 ≤ c^2 * s^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hd.le _)
  have h2 : c^2 ≤ c^2 * s^2 := Nat.le_mul_of_pos_right _ hs
  exact hcong.eq_of_lt_of_lt (by nlinarith) (by nlinarith)

theorem norm_error {c u v : ℝ} (hc : 0 < c) (hu : 0 < u) (hv : 0 < v)
    (hn : c^2 * u^2 = 2 * v^2 + c^2) :
    let z := Real.sqrt 2 / c
    u/v - z = 1 / (v^2 * (u/v + z)) ∧ 0 < u/v - z ∧ u/v - z ≤ 1 / (z * v^2) := by
  dsimp only
  have h : 0 < Real.sqrt 2 / c := by positivity
  have h' : 0 < v^2 * (u / v + Real.sqrt 2 / c) := by positivity
  have heq : u/v - Real.sqrt 2 / c = 1 / (v^2 * (u/v + Real.sqrt 2 / c)) := by
    rw [eq_div_iff h'.ne']
    field_simp
    have hh := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
    linear_combination hn - v^2 * hh
  rw [heq]
  refine ⟨rfl, by positivity, one_div_le_one_div_of_le (by positivity) ?_⟩
  rw [mul_comm (Real.sqrt 2 / c)]
  gcongr
  exact le_add_of_nonneg_left (by positivity)

theorem pell_error {k j : ℕ} (hk : 0 < k) (hj : 0 < j) :
    0 < approx k j - xi k ∧
    approx k j - xi k ≤ 1 / (xi k * (period k j : ℝ)^2) := by
  have hc := C_pos hk
  have hd := (pell_growth j).1
  have hs := hj.trans_le (period_ge hk j)
  exact (norm_error (c := C k) (u := d j) (v := period k j)
    (by exact_mod_cast hc) (by exact_mod_cast (show 0 < d j from hd))
    (by exact_mod_cast hs) (by exact_mod_cast scaled_norm k j)).2

theorem alphaJ_error {k j : ℕ} (hk : 119 ≤ k) (hj : 0 < j) :
    1 < alphaJ k j ∧ alphaJ k j < 3/2 ∧ 0 < alpha k - alphaJ k j ∧
    alpha k - alphaJ k j ≤ 1 / (xi k * (period k j : ℝ)^2) := by
  have hk' : 0 < k := by omega
  obtain ⟨_,_,h1,h2⟩ := approx_bounds hk' hj
  obtain ⟨a,b⟩ := exponent_bounds hk h1 h2
  obtain ⟨e1,e2⟩ := pell_error hk' hj
  obtain ⟨_,hp,he⟩ := exponent_gap hk (sub_pos.mp e1) h2
  exact ⟨a,b,hp,he.trans e2⟩

theorem choose_period {k J : ℕ} (hk : 0 < k) (hJ : 0 < J) (x : ℝ)
    (hx : (period k J : ℝ) ≤ x) :
    ∃ j : ℕ, J ≤ j ∧ (period k j : ℝ) ≤ x ∧ x < 6 * (period k j : ℝ) := by
  have nex : ∃ i : ℕ, x < (period k (J+i) : ℝ) := by
    obtain ⟨i,hi⟩ := exists_nat_gt x
    exact ⟨i, hi.trans_le (by exact_mod_cast ((Nat.le_add_left i J).trans (period_ge hk _)))⟩
  let m := Nat.find nex
  have hm : x < (period k (J+m) : ℝ) := Nat.find_spec nex
  have hm0 : m ≠ 0 := by intro he; rw [he,add_zero] at hm; exact hm.not_ge hx
  obtain ⟨i,hi⟩ := Nat.exists_eq_succ_of_ne_zero hm0
  have hi' : i < Nat.find nex := by change i < m; omega
  have hle : (period k (J+i) : ℝ) ≤ x := le_of_not_gt (Nat.find_min nex hi')
  rw [hi, Nat.succ_eq_add_one i, ← Nat.add_assoc] at hm
  refine ⟨J+i,by omega,hle,hm.trans_le ?_⟩
  exact_mod_cast (period_growth k (show 0 < J+i by omega)).2

end Turaudit
