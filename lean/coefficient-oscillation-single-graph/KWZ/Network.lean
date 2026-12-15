import KWZ.Cycle

/-!
# Normalizing a finite weighted network
Edges are indexed by two endpoints and one payload. Reversal interchanges
the endpoints. Zero weights are harmless.
-/
namespace KWZ.Walk
open Matrix Finset
open scoped Classical
noncomputable section

variable {V L E : Type*} [Fintype V] [Fintype E] [Fintype L]

abbrev Net (V E : Type*) := V → V → E → ℝ

def row (w : Net V E) (x : V) := ∑ y, ∑ e, w x y e

def restricted (w : Net V E) (p : V → V → E → Prop) : Net V E :=
  fun x y e => if p x y e then w x y e else 0

def avoid (w : Net V E) (p : V → V → E → Prop) (x : V) := row (restricted w p) x

def spread (w : Net V E) (p : V → Prop) (x : V) :=
  avoid w (fun _ y _ => p y) x

def visible (w : Net V E) (p : E → Prop) (x : V) :=
  avoid w (fun _ _ e => p e) x

structure Admissible (w : Net V E) (v : V → Finset L) (l : E → Finset L) (s : ℝ) : Prop where
  nn : ∀ x y e, 0 ≤ w x y e
  symm : ∀ x y e, w x y e = w y x e
  source : ∀ x, (#(v x) : ℝ) ≤ s
  payload : ∀ e, (#(l e) : ℝ) ≤ s
  localV : ∀ x y e, w x y e ≠ 0 → Disjoint (v x) (v y)
  localE : ∀ x y e, w x y e ≠ 0 → Disjoint (v x) (l e)

structure Balanced (w : Net V E) (v : V → Finset L) (l : E → Finset L) (s δ : ℝ) : Prop
    extends Admissible w v l s where
  pos : ∀ x, 0 < row w x
  prob : 0 ≤ δ
  boundV : ∀ a x, spread w (fun y => a ∈ v y) x ≤ δ * row w x
  boundE : ∀ a x, visible w (fun e => a ∈ l e) x ≤ δ * row w x

def scale (w : Net V E) (x : V) := Real.sqrt (row w x)

def matrix (g : V → ℝ) (w : Net V E) : Matrix V V ℝ :=
  Matrix.of fun x y => (∑ e, w x y e) / (g x * g y)

def select (v : V → Finset L) (a : L) : Matrix V V ℝ :=
  diagonal (fun i => if a ∈ v i then (1:ℝ) else 0)

def marked (g : V → ℝ) (w : Net V E) (l : E → Finset L) (a : L) :=
  matrix g (restricted w (fun _ _ e => a ∈ l e))

variable {w : Net V E} {v : V → Finset L} {l : E → Finset L} {s δ : ℝ}

omit [Fintype L] in
lemma Balanced.scale_pos (hg : Balanced w v l s δ) (x : V) : 0 < scale w x :=
  Real.sqrt_pos.mpr (hg.pos x)

omit [Fintype L] in
lemma Balanced.scale_eq (hg : Balanced w v l s δ) (x : V) : scale w x ^ 2 = row w x :=
  Real.sq_sqrt (hg.pos x).le

lemma sum_divide {I : Type*} [Fintype I] (f : I → ℝ) (b : ℝ) :
    (∑ i, f i) / b = ∑ i, f i / b := by simp only [div_eq_mul_inv, sum_mul]

lemma matrix_vec (u : Net V E) {g : V → ℝ} (hp : ∀ x, 0 < g x) (x : V) :
    (matrix g u *ᵥ g) x = row u x / g x := by
  simp only [matrix,mulVec,dotProduct,of_apply,row,sum_divide]
  apply sum_congr rfl
  intro y _
  rw [mul_comm,mul_sum]
  apply sum_congr rfl
  intro e _
  have hy := hp y
  have hx := hp x
  field_simp

omit [Fintype V] in
lemma matrix_symm (g : V → ℝ) (h : ∀ x y e, w x y e = w y x e) :
    (matrix g w)ᵀ = matrix g w := by
  ext x y
  simp only [matrix,transpose_apply,of_apply,h y x, mul_comm (g y)]

omit [Fintype V] in
lemma matrix_nn {g : V → ℝ} (hp : ∀ x, 0 < g x) (h : ∀ x y e, 0 ≤ w x y e)
    (x y : V) : 0 ≤ matrix g w x y :=
  div_nonneg (sum_nonneg fun e _ => h x y e) (mul_nonneg (hp x).le (hp y).le)

omit [Fintype L] in
lemma Balanced.normal (hg : Balanced w v l s δ) :
    Normal (matrix (scale w) w) (scale w) := by
  refine ⟨matrix_symm _ hg.symm,matrix_nn hg.scale_pos hg.nn,hg.scale_pos,?_⟩
  funext x
  rw [matrix_vec _ hg.scale_pos,← hg.scale_eq,div_eq_iff (hg.scale_pos x).ne',sq]

omit [Fintype L] in
lemma select_vec (v : V → Finset L) (g : V → ℝ) (a : L) (x : V) :
    (select v a *ᵥ g) x = if a ∈ v x then g x else 0 := by
  simp [select, mulVec,dotProduct,diagonal_apply,ite_mul]

lemma select_marks (v : V → Finset L) {g : V → ℝ} (hp : ∀ x, 0 < g x)
    (hv : ∀ x, (#(v x) : ℝ) ≤ s) : Marks (select v) g s := by
  constructor
  · intro a
    simp [select]
  · intro a i j
    simp only [select, diagonal_apply]
    split
    · split <;> simp
    · simp
  · intro i
    simp_rw [select_vec,← sum_filter]
    rw [show univ.filter (fun a => a ∈ v i) = v i by ext; simp,sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (hv i) (hp i).le

lemma Balanced.edge_marks (hg : Balanced w v l s δ) :
    Marks (marked (scale w) w l) (scale w) s := by
  constructor
  · intro a
    apply matrix_symm
    intro x y e
    unfold restricted
    split
    · exact hg.symm _ _ _
    · rfl
  · intro a
    apply matrix_nn hg.scale_pos
    intro x y e
    unfold restricted
    split
    · exact hg.nn _ _ _
    · exact le_rfl
  · intro i
    unfold marked
    have hx (a : L) := matrix_vec (restricted w (fun _ _ e => a ∈ l e)) hg.scale_pos i
    simp_rw [hx]
    rw [← sum_divide,div_le_iff₀ (hg.scale_pos i),mul_assoc,← sq,hg.scale_eq]
    unfold row restricted
    rw [mul_sum]
    rw [sum_comm]
    apply sum_le_sum
    intro j _
    rw [sum_comm,mul_sum]
    apply sum_le_sum
    intro e _
    calc
      _ = ∑ _a ∈ l e, w i j e := by
        rw [← show univ.filter (fun a => a ∈ l e) = l e by ext; simp, sum_filter]
        apply sum_congr rfl
        intro a _
        by_cases h : a ∈ l e <;> simp [h]
      _ ≤ _ := by
        rw [sum_const,nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (hg.payload e) (hg.nn i j e)

end
end KWZ.Walk
