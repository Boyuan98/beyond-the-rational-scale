module

public import Audit.Pell
public import Audit.Target
public import Audit.Window

/-! Conditional transfer from individual F-free models. The supply of
models is an explicit hypothesis. No existence of a forbidden graph is asserted. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit
open Filter Real SimpleGraph

def width (k j : ℕ) := period k j * (2*k-117) - d j
def size (k j p : ℕ) := p ^ width k j

theorem width_bounds {k j : ℕ} (hk : 119 ≤ k) (hj : 0 < j) :
    k * period k j ≤ width k j ∧ width k j ≤ 2 * k * period k j := by
  have h := (approx_bounds (k := k) (by omega) hj).2.1
  have h₁ := Nat.mul_le_mul_left (period k j) (show k+1 ≤ 2*k-117 by omega)
  have h₂ := Nat.mul_le_mul_left (period k j) (Nat.sub_le (2*k) 117)
  rw [Nat.mul_add,Nat.mul_one,Nat.mul_comm (period k j) k] at h₁
  rw [Nat.mul_comm (period k j) (2*k)] at h₂
  unfold width
  omega

theorem width_pos {k j : ℕ} (hk : 119 ≤ k) (hj : 0 < j) : 0 < width k j := by
  have h : 0 < k := by omega
  exact (Nat.mul_pos h (hj.trans_le (period_ge h j))).trans_le (width_bounds hk hj).1

theorem width_cast {k j : ℕ} (hk : 119 ≤ k) (hj : 0 < j) :
    (width k j : ℝ) = (period k j : ℝ) * den k (approx k j) := by
  have h : 0 < k := by omega
  have hs := hj.trans_le (period_ge h j)
  have h' := width_pos hk hj
  unfold width at h' ⊢
  rw [Nat.cast_sub (by omega),Nat.cast_mul,Nat.cast_sub (by omega)]
  have hp : (0:ℝ) < period k j := by exact_mod_cast hs
  unfold den approx
  push_cast
  field_simp

open scoped Classical in
def ModelSupply {V : Type*} (F : SimpleGraph V) (k J p₀ : ℕ) (c : ℝ) : Prop :=
  ∀ j : ℕ, J ≤ j → ∀ p : ℕ, GoodPrime k p₀ (period k j) p →
    ∃ m : ℕ, ∃ G : SimpleGraph (Fin m), m ≤ 4 * size k j p ∧ F.Free G ∧
      c * (size k j p : ℝ) ^ alphaJ k j ≤ (G.edgeFinset.card : ℝ)

def Blocks (f : ℕ → ℝ) (k J p₀ : ℕ) (c : ℝ) : Prop :=
  ∀ j : ℕ, J ≤ j → ∀ p : ℕ, GoodPrime k p₀ (period k j) p →
    ∀ n : ℕ, 4 * size k j p ≤ n →
      c * (size k j p : ℝ) ^ alphaJ k j ≤ f n

theorem blocks_of_model_supply {V : Type*} {F : SimpleGraph V} {k J p₀ : ℕ} {c : ℝ}
    (hs : Shape F) (hm : ModelSupply F k J p₀ c) : Blocks (ex F) k J p₀ c := by
  intro j hj p hp n hn
  obtain ⟨m,G,hw,hfree,he⟩ := hm j hj p hp
  exact he.trans (pad_bound hs hfree (hw.trans hn))

theorem block_log {k j p : ℕ} :
    log (size k j p : ℝ) = (width k j : ℝ) * log p := by
  rw [size, Nat.cast_pow, Real.log_pow]

def budget (n : ℕ) : ℝ := log (n : ℝ) - log 4
theorem budget_tendsto : Tendsto budget atTop atTop := by
  unfold budget
  simpa only [sub_eq_add_neg,Function.comp_def] using
    (tendsto_atTop_add_const_right atTop (-log 4)
      (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))))

theorem fits {k j p n : ℕ} (hp : 0 < p) (hn : 0 < n)
    (h : (width k j : ℝ) * log p ≤ budget n) : 4 * size k j p ≤ n := by
  have hm : 0 < size k j p := pow_pos hp _
  have hr : (0 : ℝ) < size k j p := by exact_mod_cast hm
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hlog : log (4 * (size k j p : ℝ)) ≤ log n := by
    rw [Real.log_mul (by norm_num) hr.ne',block_log]
    unfold budget at h
    linarith
  have h' := Real.exp_le_exp.mpr hlog
  rw [Real.exp_log (by positivity),Real.exp_log hn'] at h'
  exact_mod_cast h'

theorem lower_of_log_loss {f : ℕ → ℝ} {k J p₀ : ℕ} {c a R : ℝ}
    (hc : 0 < c) (hb : Blocks f k J p₀ c)
    (h : ∀ᶠ n : ℕ in atTop, ∃ j p : ℕ, J ≤ j ∧ GoodPrime k p₀ (period k j) p ∧
      4 * size k j p ≤ n ∧
      log (n : ℝ)*a - log (size k j p : ℝ)*alphaJ k j ≤ R) :
    Lower f a := by
  refine ⟨c * exp (-R),by positivity,?_⟩
  filter_upwards [h,eventually_gt_atTop 0] with n h' hn
  obtain ⟨j,p,hj,hp,hfit,hloss⟩ := h'
  apply le_trans _ (hb j hj p hp n hfit)
  have hm : 0 < size k j p := pow_pos hp.1.pos _
  rw [Real.rpow_def_of_pos (by exact_mod_cast hn : (0 : ℝ) < n),
    Real.rpow_def_of_pos (by exact_mod_cast hm : (0 : ℝ) < size k j p),
    mul_assoc, ← Real.exp_add]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) hc.le

end Turaudit
