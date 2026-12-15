import KWZ.Mark

/-!
# Marks on the source and the outgoing edge
A single test on two different steps detects all collisions. The only
additional assumptions concern disjointness within one edge.
-/

namespace KWZ.Walk
open Matrix Finset
variable {V L : Type*} [Fintype V] [Fintype L] [DecidableEq V]
  {M : Matrix V V ℝ} {h : V → ℝ} {s δ : ℝ} {B P : L → Matrix V V ℝ}
  {j k r : ℕ}

structure LocalMarks (M : Matrix V V ℝ) (P B : L → Matrix V V ℝ)
    (h : V → ℝ) (s δ : ℝ) : Prop extends Colored M P B h s δ where
  nonneg : 0 ≤ s
  adjacent : ∀ a, P a * M * P a = 0
  incident : ∀ a, P a * B a = 0

lemma LocalMarks.sign (hg : LocalMarks M P B h s δ) (r : ℕ) :
    0 ≤ s*δ*trace (M^(2*r)) := by
  apply mul_nonneg (mul_nonneg hg.nonneg hg.prob)
  rw [even_trace hg.normal.symm]
  exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _

lemma LocalMarks.VV (hg : LocalMarks M P B h s δ) (he : j+k = 2*r) :
    ∑ a, trace (P a * M * M^j * (P a * M) * M^k) ≤ s*δ*trace (M^(2*r)) := by
  have hf (a : L) : P a*M*M^j*(P a*M) = P a*M*M^j*P a*M := by rw [← Matrix.mul_assoc (P a * M * M^j)]
  simp_rw [hf]
  by_cases hj : j = 0
  · subst j
    simp only [pow_zero,mul_one,hg.adjacent,zero_mul,trace_zero,sum_const_zero]
    exact hg.sign r
  by_cases hk : k = 0
  · subst k
    simp only [pow_zero,mul_one]
    apply le_trans _ (hg.sign r)
    apply sum_nonpos
    intro a _
    rw [Matrix.mul_assoc (P a * M * M^j),trace_mul_comm,← Matrix.mul_assoc,
      ← Matrix.mul_assoc (P a * M) (P a),hg.adjacent, zero_mul, zero_mul, trace_zero]
  · apply le_trans _ (hg.bound_VV (r := r) (j := j+1) (k := k+1) (by omega) (by omega) (by omega))
    apply sum_le_sum
    intro a _
    rw [pow_succ',pow_succ']
    simp only [Matrix.mul_assoc,le_refl]

lemma LocalMarks.VE (hg : LocalMarks M P B h s δ) (he : j+k = 2*r) :
    ∑ a, trace (P a * M * M^j * B a * M^k) ≤ s*δ*trace (M^(2*r)) := by
  by_cases hk : k = 0
  · subst k
    apply le_trans _ (hg.sign r)
    apply sum_nonpos
    intro a _
    have h' := congrArg Matrix.transpose (hg.incident a)
    rw [transpose_mul,hg.verts.symm,hg.edges.symm,transpose_zero] at h'
    rw [pow_zero,mul_one,trace_mul_cycle,← Matrix.mul_assoc,h',zero_mul,zero_mul,trace_zero]
  · apply le_trans _ (hg.bound_VE (r := r) (j := j+1) (k := k) (by omega) (by omega) (by omega))
    apply sum_le_sum
    intro a _
    rw [pow_succ',← Matrix.mul_assoc]
    
noncomputable def combined (M : Matrix V V ℝ) (P B : L → Matrix V V ℝ)
    (a : L) : Matrix V V ℝ := P a * M + B a

theorem collision_bound (hg : LocalMarks M P B h s δ) (he : j+k = 2*r) :
    ∑ a, trace (combined M P B a * M^j * combined M P B a * M^k)
      ≤ 4 * s * δ * trace (M^(2*r)) := by
  have hev : ∑ a, trace (B a * M^j * (P a * M) * M^k) ≤ s*δ*trace (M^(2*r)) := by
    apply le_trans _ (hg.VE (by omega : k+j=2*r))
    apply sum_le_sum
    intro a _
    rw [Matrix.mul_assoc (B a*M^j),trace_mul_comm,← Matrix.mul_assoc]
  simp only [combined,add_mul,mul_add,trace_add,sum_add_distrib]
  linarith only [hg.VV he, hg.VE he, hev, hg.bound_EE he]

end KWZ.Walk
