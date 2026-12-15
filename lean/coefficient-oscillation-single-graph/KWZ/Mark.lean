import KWZ.Schur

/-! # Common estimates for vertex, edge and mixed pairs of marks -/
namespace KWZ.Walk
open Matrix Finset
variable {V L : Type*} [Fintype V] [Fintype L] [DecidableEq V]
  {M A Z : Matrix V V ℝ} {h : V → ℝ} {s δ : ℝ} {B P : L → Matrix V V ℝ}

structure Normal (M : Matrix V V ℝ) (h : V → ℝ) : Prop where
  symm : Mᵀ = M
  nn : ∀ i j, 0 ≤ M i j
  pos : ∀ i, 0 < h i
  fixed : M *ᵥ h = h

structure Marks (F : L → Matrix V V ℝ) (h : V → ℝ) (s : ℝ) : Prop where
  symm : ∀ a, (F a)ᵀ = F a
  nn : ∀ a i j, 0 ≤ F a i j
  count : ∀ i, ∑ a, (F a *ᵥ h) i ≤ s * h i

omit [DecidableEq V] in
lemma nonneg_mul (ha : ∀ i j, 0 ≤ A i j) (hb : ∀ i j, 0 ≤ Z i j) (i j : V) :
    0 ≤ (A * Z) i j := sum_nonneg (fun x _ => mul_nonneg (ha i x) (hb x j))

omit [DecidableEq V] in
lemma vec_le (ha : ∀ i j, 0 ≤ A i j) {x y : V → ℝ} (hxy : ∀ i, x i ≤ δ * y i)
    (i : V) : (A *ᵥ x) i ≤ δ * (A *ᵥ y) i := by
  change (A *ᵥ x) i ≤ (δ • A *ᵥ y) i
  rw [← mulVec_smul]
  exact sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hxy j) (ha i j)

lemma bound_marked (hm : Normal M h) (hb : Marks B h s)
    (hz : Zᵀ = Z) (hn : ∀ i j, 0 ≤ Z i j) (hd : 0 ≤ δ)
    (hdif : ∀ a i, (Z *ᵥ B a *ᵥ h) i ≤ δ * h i) (r : ℕ) :
    ∑ a, trace (B a * Z * B a * M^(2*r)) ≤ s*δ*trace (M^(2*r)) := by
  rw [← trace_sum, ← sum_mul]
  apply schur_trace hm.symm _ _ hm.pos
  · intro i
    rw [sum_mulVec, Finset.sum_apply]
    calc
      _ ≤ ∑ a, δ * (B a *ᵥ h) i := by
        apply sum_le_sum
        intro a _
        rw [← mulVec_mulVec, ← mulVec_mulVec]
        exact vec_le (hb.nn a) (hdif a) _
      _ ≤ s*δ*h i := by
        rw [← mul_sum, mul_comm s, mul_assoc]
        exact mul_le_mul_of_nonneg_left (hb.count i) hd
  · rw [transpose_sum]
    apply sum_congr rfl
    intro a _
    rw [transpose_mul,transpose_mul,hz,hb.symm, Matrix.mul_assoc]
  · intro i j
    rw [Matrix.sum_apply]
    exact sum_nonneg fun a _ => nonneg_mul (nonneg_mul (hb.nn a) hn) (hb.nn a) i j

lemma edge_marked (hm : Normal M h) (hb : Marks B h s) (hd : 0 ≤ δ)
    (hdif : ∀ a i, (B a *ᵥ h) i ≤ δ * h i) (r : ℕ) :
    ∑ a, trace ((B a)^2 * M^(2*r)) ≤ s*δ*trace (M^(2*r)) := by
  have ht := bound_marked (Z := 1) hm hb (by simp)
    (fun i j => by rw [one_apply]; split <;> simp) hd (by simpa using hdif) r
  simpa only [mul_one, sq] using ht

lemma vertex_marked (hm : Normal M h) (hp : Marks P h s) (hd : 0 ≤ δ)
    (hdif : ∀ a i, (M *ᵥ P a *ᵥ h) i ≤ δ * h i) (r : ℕ) :
    ∑ a, trace (P a * M^2 * P a * M^(2*r)) ≤ s*δ*trace (M^(2*r)) := by
  apply bound_marked hm hp (by rw [transpose_pow,hm.symm])
    (by rw [sq]; exact nonneg_mul hm.nn hm.nn) hd
  intro a i
  rw [sq, ← mulVec_mulVec]
  simpa only [hm.fixed] using vec_le hm.nn (hdif a) i


/-- A uniform bound for two of the same or different kinds of positions. -/
structure Colored (M : Matrix V V ℝ) (P B : L → Matrix V V ℝ)
    (h : V → ℝ) (s δ : ℝ) : Prop where
  normal : Normal M h
  verts : Marks P h s
  edges : Marks B h s
  prob : 0 ≤ δ
  spreadV : ∀ a i, (M *ᵥ P a *ᵥ h) i ≤ δ * h i
  spreadE : ∀ a i, (B a *ᵥ h) i ≤ δ * h i

variable {j k r : ℕ}

theorem Colored.bound_EE (hg : Colored M P B h s δ) (he : j+k = 2*r) :
    ∑ a, trace (B a*M^j*B a*M^k) ≤ s*δ*trace (M^(2*r)) := by
  apply le_trans _ (edge_marked hg.normal hg.edges hg.prob hg.spreadE r)
  rw [show k = 2*r-j by omega]
  exact sum_le_sum fun a _ => edge_interpolate hg.normal.symm (hg.edges.symm a) (by omega)

theorem Colored.bound_VV (hg : Colored M P B h s δ)
    (hj : 2 ≤ j) (hk : 2 ≤ k) (he : j+k = 2*r+2) :
    ∑ a, trace (P a*M^j*P a*M^k) ≤ s*δ*trace (M^(2*r)) := by
  apply le_trans _ (vertex_marked hg.normal hg.verts hg.prob hg.spreadV r)
  apply sum_le_sum
  intro a _
  have h' := vertex_interpolate (r := r+1) (j := j) hg.normal.symm (hg.verts.symm a)
    hj (by omega)
  rw [show 2*(r+1)-j=k by omega,show 2*(r+1)-2=2*r by omega] at h'
  exact h'

theorem Colored.bound_VE (hg : Colored M P B h s δ)
    (hj : 1 ≤ j) (hk : 1 ≤ k) (he : j+k = 2*r+1) :
    ∑ a, trace (P a*M^j*B a*M^k) ≤ s*δ*trace (M^(2*r)) := by
  have hm := sum_le_sum (s := univ) fun a _ =>
    mixed_interpolate hg.normal.symm (hg.verts.symm a) (hg.edges.symm a) hj hk he
  rw [sum_add_distrib, ← mul_sum] at hm
  linarith only [hm,vertex_marked hg.normal hg.verts hg.prob hg.spreadV r,
    edge_marked hg.normal hg.edges hg.prob hg.spreadE r]

theorem Colored.bound_EV (hg : Colored M P B h s δ)
    (hj : 1 ≤ j) (hk : 1 ≤ k) (he : j+k = 2*r+1) :
    ∑ a, trace (B a*M^j*P a*M^k) ≤ s*δ*trace (M^(2*r)) := by
  apply le_trans _ (hg.bound_VE hk hj (by omega : k+j=2*r+1))
  apply sum_le_sum
  intro a _
  rw [Matrix.mul_assoc (B a*M^j),trace_mul_comm,← Matrix.mul_assoc]

end KWZ.Walk
