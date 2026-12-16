module

public import Audit.LossPowers

/-! The scales in the paper satisfy the numerical inequalities used
by the fixed-k proof. The floor in the lower degree test is explicit. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.LossPower
open Real Filter
variable {N e d E : ℝ} {k n : ℕ}

theorem eta_delta (hk : 10^40 < k) :
    0 < eta k ∧ eta k ≤ 1/100 ∧ 20*eta k ≤ delta k ∧ delta k ≤ 1/2 := by
  have hk' : (20^2:ℝ)^2 < k := by exact_mod_cast (show (20^2)^2 < k by omega)
  have h₁ := Real.lt_sqrt_of_sq_lt hk'
  have h₂ := Real.lt_sqrt_of_sq_lt h₁
  have h₃ : 0 < Real.sqrt k := by linarith
  have h₄ : 0 < Real.sqrt (Real.sqrt k) := by linarith
  have sqd := Real.sq_sqrt h₃.le
  unfold eta delta
  refine ⟨by positivity,?_,?_,?_⟩
  · field_simp
    linarith
  · field_simp
    nlinarith
  · field_simp
    linarith

theorem root_pow {t : ℝ} (hn : 0 ≤ N) : (N^2)^t = N^(2*t) := by
  rw [← rpow_two,rpow_mul hn]

theorem size_lower (hk : 10^40 < k) (hn : 1 < N) (hn' : (n:ℝ)=N^2)
    (he : (n:ℝ)^alpha k ≤ E) : N^(3-eta k) ≤ E := by
  rw [hn',root_pow (zero_le_one.trans hn.le)] at he
  apply le_trans _ he
  exact rpow_le_rpow_of_exponent_le hn.le (by
    have ht := (scale_exponents hk).2.2.1
    unfold minPower at ht
    linarith)

theorem cap_range (s : Scale N (eta k) (delta k)) (hn : (n:ℝ)=N^2) :
    1 ≤ Cap.cap n (degreePower k) ∧ (Cap.cap n (degreePower k):ℝ) ≤ N^(1+eta k) := by
  have hp := zero_le_one.trans s.one.le
  have he : (n:ℝ)^degreePower k = N^(1+eta k) := by
    rw [hn,root_pow hp,degreePower,show 2*((1+eta k)/2)=1+eta k from by ring]
  unfold Cap.cap
  rw [he]
  have hu := one_le_rpow s.one.le (show 0 ≤ 1+eta k by linarith [s.ep])
  exact ⟨(Nat.le_floor (by simpa using hu)),Nat.floor_le (zero_le_one.trans hu)⟩

def qsize (N e : ℝ) := ⌊2*N^(1-2*e)⌋₊

theorem q_range (s : Scale N e d) (hE : N^(3-e) ≤ E) (hn : (n:ℝ)=N^2) :
    N^(1-2*e) ≤ qsize N e ∧ ((3*qsize N e:ℕ):ℝ) ≤ E/(8*n) := by
  have hp : 0 < N := zero_lt_one.trans s.one
  have hq := one_le_rpow s.one.le (show 0 ≤ 1-2*e by linarith [s.tiny])
  unfold qsize
  constructor
  · linarith [Nat.lt_floor_add_one (2*N^(1-2*e))]
  · rw [hn,le_div_iff₀ (by positivity),Nat.cast_mul,Nat.cast_ofNat]
    have hl : 48*N^(1-2*e)*N^2 ≤ N^(3-e) := by
      have h₁ := prod s.one (zero_le_one.trans hq)
        (le_trans (by norm_num : (48:ℝ) ≤ 2080) s.large) le_rfl
        (z:=1-e) (by linarith)
      exact prod s.one (sq_nonneg _) h₁ (B:=2) (by rw [rpow_two]) (by linarith)
    apply le_trans _ (hl.trans hE)
    have h₂ := Nat.floor_le (show 0 ≤ 2*N^(1-2*e) by positivity)
    linarith [mul_le_mul_of_nonneg_right h₂ (sq_nonneg N)]

theorem expense (s : Scale N e d) (hE : N^(3-e) ≤ E)
    (hh : N^(1-2*e) ≤ E/(8*n)) : N^(5-11*e) ≤ E*(E/(8*n))^2 := by
  have hp : 0 < N := zero_lt_one.trans s.one
  apply le_trans _ (mul_le_mul hE (pow_le_pow_left₀ (rpow_nonneg hp.le _) hh 2)
    (sq_nonneg _) ((rpow_nonneg hp.le _).trans hE))
  rw [← rpow_mul_natCast hp.le,← rpow_add hp]
  exact rpow_le_rpow_of_exponent_le s.one.le (by push_cast;linarith [s.ep])

end Turaudit.LossPower
