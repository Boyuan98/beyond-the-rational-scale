module

public import Audit.Blocks

/-! Lower bounds without a growing-modulus theorem.
The dependence of the fixed Pell index on the requested loss is explicit. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit
open Filter Real

variable {f : ℕ → ℝ} {k J p₀ : ℕ} {c : ℝ}

theorem choose_fixed_index (hk : 119 ≤ k) (hJ : 0 < J) {δ : ℝ} (hδ : 0 < δ) :
    ∃ j : ℕ, J ≤ j ∧ alpha k - δ < alphaJ k j := by
  have hk' : 0 < k := by omega
  have hx := (xi_bounds hk').1
  obtain ⟨m,hm⟩ := exists_nat_gt (1 / (δ * xi k))
  let j := max J m
  have hj : 0 < j := hJ.trans_le (le_max_left _ _)
  have hms : m ≤ period k j := (le_max_right J m).trans (period_ge hk' _)
  have hs : (1 : ℝ) ≤ period k j := by exact_mod_cast (hj.trans_le (period_ge hk' _))
  have hm' : 1 / (δ * xi k) < (period k j : ℝ)^2 :=
    lt_of_lt_of_le (lt_of_lt_of_le hm (by exact_mod_cast hms : (m : ℝ) ≤ period k j))
      (by nlinarith)
  have hp : (0 : ℝ) < period k j := by linarith
  have hsmall : 1 / (xi k * (period k j : ℝ)^2) < δ := by
    rw [div_lt_iff₀ (by positivity)]
    rw [div_lt_iff₀ (by positivity)] at hm'
    linarith
  have he := (alphaJ_error hk hj).2.2.2
  exact ⟨j,le_max_left _ _,by linarith⟩

/-- Bare infinitude suffices for arbitrarily large orders at the fixed index. -/
theorem subsequence_at_index (hk : 119 ≤ k) (hJ : 0 < J)
    (hb : Blocks f k J p₀ c) {j : ℕ} (hj : J ≤ j) (N : ℕ) :
    ∃ n : ℕ, N < n ∧ (c / (4 : ℝ)^alphaJ k j) * (n : ℝ)^alphaJ k j ≤ f n := by
  have hs := (hJ.trans_le hj).trans_le (period_ge (show 0 < k by omega) j)
  obtain ⟨p,hp,hbig,hcong⟩ := Nat.exists_prime_gt_modEq_one
    (max N (cutoff k p₀ (period k j))) hs.ne'
  have hg : GoodPrime k p₀ (period k j) p := ⟨hp,hcong,(le_max_right _ _).trans_lt hbig⟩
  let M := size k j p
  have hM : p ≤ M := Nat.le_self_pow (width_pos hk (hJ.trans_le hj)).ne' p
  have hN : N < p := (le_max_left _ _).trans_lt hbig
  refine ⟨4*M, by omega, le_trans ?_ (hb j hj p hg (4*M) le_rfl)⟩
  rw [Nat.cast_mul,Nat.cast_ofNat,Real.mul_rpow (by norm_num) (Nat.cast_nonneg M)]
  change c / (4 : ℝ)^alphaJ k j * ((4 : ℝ)^alphaJ k j * (M : ℝ)^alphaJ k j) ≤
    c * (M : ℝ)^alphaJ k j
  rw [← mul_assoc,div_mul_cancel₀ _ (by positivity)]

/-- Fixed q and the AP prime number theorem give every large order at alphaJ. -/
theorem lower_at_index (hk : 119 ≤ k) (hJ : 0 < J) (hc : 0 < c)
    (hb : Blocks f k J p₀ c) {j : ℕ} (hj : J ≤ j) : Lower f (alphaJ k j) := by
  have hj' := hJ.trans_le hj
  have hs := hj'.trans_le (period_ge (show 0 < k by omega) j)
  have hw : (0 : ℝ) < width k j := by exact_mod_cast width_pos hk hj'
  have ha : 0 < alphaJ k j := (by linarith [(alphaJ_error hk hj').1])
  let R : ℝ := (log 4 + (width k j : ℝ) * log 2) * alphaJ k j
  apply lower_of_log_loss (R := R) hc hb
  have hy := Real.tendsto_exp_atTop.comp (budget_tendsto.atTop_div_const hw)
  filter_upwards [hy.eventually (half_window_fixed hs (cutoff k p₀ (period k j))),
    eventually_gt_atTop (0 : ℕ)] with n h hn
  change ∃ p : ℕ, cutoff k p₀ (period k j) < p ∧ p.Prime ∧
    p ≡ 1 [MOD period k j] ∧ exp (budget n / width k j) / 2 < (p : ℝ) ∧
    (p : ℝ) ≤ exp (budget n / width k j) at h
  obtain ⟨p,hcp,hp,hcong,h1,h2⟩ := h
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hhi := (Real.log_le_iff_le_exp hp').mpr h2
  have hlo := Real.log_lt_log (by positivity) h1
  rw [Real.log_div (by positivity) (by norm_num), Real.log_exp] at hlo
  have hfit : (width k j : ℝ) * log p ≤ budget n := by
    rw [mul_comm]
    exact (le_div_iff₀ hw).mp hhi
  refine ⟨j,p,hj,⟨hp,hcong,hcp⟩, fits hp.pos hn hfit,?_⟩
  have h' : budget n < (log p + log 2) * (width k j : ℝ) :=
    (div_lt_iff₀ hw).mp (by linarith)
  rw [block_log, ← sub_mul]
  unfold R
  apply mul_le_mul_of_nonneg_right _ ha.le
  unfold budget at h'
  linarith

theorem lower_all_losses (hk : 119 ≤ k) (hJ : 0 < J) (hc : 0 < c)
    (hb : Blocks f k J p₀ c) : ∀ δ : ℝ, 0 < δ → Lower f (alpha k - δ) := by
  intro δ hδ
  obtain ⟨j,hj,he⟩ := choose_fixed_index hk hJ hδ
  obtain ⟨d₀,hd,hd'⟩ := lower_at_index hk hJ hc hb hj
  refine ⟨d₀,hd,?_⟩
  filter_upwards [hd',eventually_ge_atTop (1 : ℕ)] with n hn h1
  exact (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast h1 : (1 : ℝ) ≤ n) he.le) hd.le).trans hn

theorem weak_of_losses {a : ℝ}
    (hl : ∀ δ : ℝ, 0 < δ → Lower f (a - δ)) (hu : Upper f a) : WeakRate f a := by
  intro ε hε
  have hε₂ : 0 < ε / 2 := by linarith
  obtain ⟨d₀,hd,hl'⟩ := hl (ε/2) hε₂
  obtain ⟨D,hD,hu'⟩ := hu
  have h1 := (tendsto_rpow_atTop hε₂).comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have h2 := (tendsto_rpow_atTop hε).comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [hl',hu',h1.eventually (eventually_ge_atTop (1/d₀)),
    h2.eventually (eventually_ge_atTop D), eventually_gt_atTop (0 : ℕ)]
      with n hlow hupp hsmall hbig hn
  change 1/d₀ ≤ (n : ℝ)^(ε/2) at hsmall
  change D ≤ (n : ℝ)^ε at hbig
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  constructor
  · apply le_trans _ hlow
    rw [show a-ε/2 = (a-ε)+ε/2 by ring,Real.rpow_add hn',mul_left_comm,
      ← mul_one ((n : ℝ)^(a-ε))] -- the factor one is absorbed by d₀ n^(ε/2)
    have hx := (div_le_iff₀ hd).mp hsmall
    nlinarith [mul_le_mul_of_nonneg_left hx (Real.rpow_nonneg hn'.le (a-ε))]
  · apply le_trans hupp
    rw [Real.rpow_add hn',mul_comm D]
    exact mul_le_mul_of_nonneg_left hbig (by positivity)

theorem weak_from_models {V : Type*} {F : SimpleGraph V} (hk : 119 ≤ k)
    (hJ : 0 < J) (hc : 0 < c) (hs : Shape F) (hm : ModelSupply F k J p₀ c)
    (hu : Upper (ex F) (alpha k)) : WeakRate (ex F) (alpha k) :=
  weak_of_losses (lower_all_losses hk hJ hc (blocks_of_model_supply hs hm)) hu

end Turaudit
