import KWZ.Trace

/-! # A norm-free bound for adjacent even moments -/

namespace KWZ.Walk
open Matrix Finset

variable {V : Type*} [Fintype V] [DecidableEq V]
  {M : Matrix V V ℝ} {h : V → ℝ}

lemma fixed_pow (hm : M *ᵥ h = h) (r : ℕ) : M^r *ᵥ h = h := by
  induction r with
  | zero => simp
  | succ r ih => rw [pow_succ, ← mulVec_mulVec, hm, ih]

lemma even_trace (hm : Mᵀ = M) (r : ℕ) :
    trace (M^(2*r)) = ∑ i, ∑ j, ((M^r) i j)^2 := by
  rw [two_mul, pow_add]
  have ht : (M^r)ᵀ = M^r := by rw [transpose_pow,hm]
  nth_rw 2 [← ht]
  simp only [trace, diag_apply, mul_apply, transpose_apply, sq]

theorem unit_moment [Nonempty V] (hs : Mᵀ = M) (hm : M *ᵥ h = h)
    (hp : ∀ v, 0 < h v) (r : ℕ) : 1 ≤ trace (M^(2*r)) := by
  have hq : 0 < ∑ i, (h i)^2 :=
    sum_pos (fun i _ => sq_pos_of_pos (hp i)) univ_nonempty
  have hv (i : V) : (h i)^2 ≤ (∑ j, ((M^r) i j)^2) * ∑ j, (h j)^2 := by
    have hx := sum_mul_sq_le_sq_mul_sq univ ((M^r) i) h
    rw [← show (M^r *ᵥ h) i = h i from congrFun (fixed_pow hm r) i]
    exact hx
  apply le_of_mul_le_mul_right _ hq
  rw [one_mul,even_trace hs,sum_mul]
  exact sum_le_sum fun i _ => hv i

lemma last_difference {b : ℕ → ℝ} (hc : ∀ i, 2*b (i+1) ≤ b i + b (i+2))
    {r : ℕ} (hd : b (r+1) < b r) : b (r+1) < b 0 := by
  induction r with
  | zero => exact hd
  | succ r ih =>
    have he := hc r
    exact hd.trans (ih (by linarith))

theorem convex_even (hs : Mᵀ = M) (i : ℕ) :
    2 * trace (M^(2*(i+1))) ≤ trace (M^(2*i)) + trace (M^(2*(i+2))) := by
  have hx := frob (M^i) (M^(i+2))
  rw [transpose_pow,transpose_pow,hs,← pow_add,← pow_add,← pow_add,
    show i+(i+2)=2*(i+1) by omega,show i+i=2*i by omega,
    show i+2+(i+2)=2*(i+2) by omega] at hx
  exact hx

theorem moment_ratio [Nonempty V] (hs : Mᵀ = M) (hm : M *ᵥ h = h) (hp : ∀ v, 0 < h v)
    {s : ℝ} (hs' : 0 < s) (r : ℕ) (hn : Fintype.card V ≤ s^(2*(r+1))) :
    trace (M^(2*r)) ≤ s^2 * trace (M^(2*(r+1))) := by
  let b := fun i => trace ((s • M)^(2*i))
  have he (i : ℕ) : b i = s^(2*i) * trace (M^(2*i)) := by
    rw [show b i = trace ((s • M)^(2*i)) from rfl,smul_pow,trace_smul,smul_eq_mul]
  have hn' : b 0 ≤ b (r+1) := by
    rw [he,he,mul_zero,pow_zero,pow_zero,trace_one,one_mul]
    exact hn.trans (le_mul_of_one_le_right (pow_nonneg hs'.le _) (unit_moment hs hm hp _))
  have hh : (s • M)ᵀ = s • M := by rw [transpose_smul,hs]
  have hm' : b r ≤ b (r+1) := le_of_not_gt fun ht =>
    hn'.not_gt (last_difference (b := b) (convex_even hh) ht)
  rw [he, he,show 2*(r+1)=2*r+2 by omega,pow_add s, mul_assoc] at hm'
  exact le_of_mul_le_mul_left hm' (pow_pos hs' _)

end KWZ.Walk
