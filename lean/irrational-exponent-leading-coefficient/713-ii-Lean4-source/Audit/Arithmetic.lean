module

public import Mathlib.NumberTheory.PrimesCongruentOne
public import Mathlib.NumberTheory.Real.Irrational
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-! Arithmetic used in §§1–4 of the 44-page discussion draft.
The bound k ≥ 119 in this file is only an arithmetic hypothesis. -/
@[expose] public section
set_option autoImplicit false
noncomputable section

namespace Turaudit

def C (k : ℕ) := 10000 * k
def xi (k : ℕ) : ℝ := Real.sqrt 2 / (C k : ℝ)
def den (k : ℕ) (w : ℝ) := 2 * (k : ℝ) - 117 - w
def exponent (k : ℕ) (w : ℝ) := 2 - (k : ℝ) / den k w
def alpha (k : ℕ) := exponent k (xi k)
def nu (k : ℕ) := ((k : ℝ) - 117 - xi k) / (k : ℝ)

theorem choose_k (K : ℕ) :
    ∃ k : ℕ, Nat.Prime k ∧ K < k ∧ k ≡ 1 [MOD 117] :=
  Nat.exists_prime_gt_modEq_one K (by decide)

theorem C_pos {k : ℕ} (hk : 0 < k) : 0 < C k := Nat.mul_pos (by decide) hk

theorem xi_irrational {k : ℕ} (hk : 0 < k) : Irrational (xi k) :=
  irrational_sqrt_two.div_natCast (C_pos hk).ne'

theorem alpha_irrational {k : ℕ} (hk : 0 < k) : Irrational (alpha k) := by
  have h : Irrational (den k (xi k)) := by
    convert (((xi_irrational hk).natCast_sub (2 * k)).sub_natCast 117) using 1
    unfold den
    push_cast
    ring
  simpa [alpha, exponent] using ((h.natCast_div hk.ne').natCast_sub 2)

theorem xi_bounds {k : ℕ} (hk : 0 < k) :
    0 < xi k ∧ xi k < 1 ∧ xi k / (k : ℝ) < 1 / (20 * (k : ℝ)^2) := by
  have kc : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have kp : (0 : ℝ) < k := by linarith
  have z : Real.sqrt 2 < 2 := (Real.sqrt_lt (by norm_num) (by norm_num)).2 (by norm_num)
  simp only [xi, C, Nat.cast_mul, Nat.cast_ofNat]
  refine ⟨by positivity, (div_lt_iff₀ (by positivity)).2 (by linarith), ?_⟩
  field_simp
  linarith

theorem den_bounds {k : ℕ} {w : ℝ} (hk : 119 ≤ k) (hw : 0 < w) (hw' : w < 1) :
    (k : ℝ) < den k w ∧ den k w < 2 * k := by
  have kc : (119 : ℝ) ≤ k := by exact_mod_cast hk
  unfold den
  constructor <;> linarith

theorem exponent_bounds {k : ℕ} {w : ℝ} (hk : 119 ≤ k) (hw : 0 < w) (hw' : w < 1) :
    1 < exponent k w ∧ exponent k w < 3 / 2 := by
  obtain ⟨h1,h2⟩ := den_bounds hk hw hw'
  have hd : 0 < den k w := lt_of_le_of_lt (Nat.cast_nonneg k) h1
  have a : (k : ℝ) / den k w < 1 := (div_lt_iff₀ hd).2 (by linarith)
  have b : 1 / 2 < (k : ℝ) / den k w := (lt_div_iff₀ hd).2 (by linarith)
  unfold exponent
  constructor <;> linarith

theorem alpha_bounds {k : ℕ} (hk : 119 ≤ k) : 1 < alpha k ∧ alpha k < 3 / 2 := by
  obtain ⟨h1,h2,_⟩ := xi_bounds (show 0 < k by omega)
  exact exponent_bounds hk h1 h2

theorem normalise {k : ℕ} (hk : 119 ≤ k) :
    0 < nu k ∧ 1 + nu k = den k (xi k) / (k : ℝ) ∧
    alpha k = 1 + nu k / (1 + nu k) ∧
    3 - 2 * alpha k = (117 + xi k) / den k (xi k) := by
  have kc : (119 : ℝ) ≤ k := by exact_mod_cast hk
  obtain ⟨hx,hx',_⟩ := xi_bounds (show 0 < k by omega)
  have kp : (0 : ℝ) < k := by linarith
  have hd : 0 < den k (xi k) := kp.trans (den_bounds hk hx hx').1
  have hn : 1 + nu k = den k (xi k) / (k : ℝ) := by
    unfold nu den
    field_simp
    ring
  refine ⟨div_pos (by linarith) kp, hn, ?_, ?_⟩
  · rw [hn]
    unfold alpha exponent nu
    field_simp
    unfold den
    ring
  · unfold alpha exponent
    field_simp
    unfold den
    ring

theorem exponent_gap {k : ℕ} {w : ℝ} (hk : 119 ≤ k) (hw : xi k < w) (hw' : w < 1) :
    alpha k - exponent k w =
      k * (w - xi k) / (den k w * den k (xi k)) ∧
    0 < alpha k - exponent k w ∧ alpha k - exponent k w ≤ w - xi k := by
  obtain ⟨hx,hx',_⟩ := xi_bounds (show 0 < k by omega)
  have kc : (119 : ℝ) ≤ k := by exact_mod_cast hk
  have kp : (0 : ℝ) < k := by linarith
  have dl := (den_bounds hk (hx.trans hw) hw').1
  have dr := (den_bounds hk hx hx').1
  have d1 := kp.trans dl
  have d2 := kp.trans dr
  have eq : alpha k - exponent k w = k * (w - xi k) / (den k w * den k (xi k)) := by
    unfold alpha exponent
    field_simp
    unfold den
    ring
  rw [eq]
  have h : 0 < w - xi k := sub_pos.mpr hw
  refine ⟨rfl, by positivity, (div_le_iff₀ (by positivity)).2 ?_⟩
  rw [mul_comm _ (w - xi k)]
  apply mul_le_mul_of_nonneg_left _ h.le
  exact dl.le.trans (le_mul_of_one_le_right d1.le (by linarith))

end Turaudit
