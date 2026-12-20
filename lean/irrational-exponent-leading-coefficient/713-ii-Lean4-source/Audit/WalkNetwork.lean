module

public import Audit.WalkCriterion

/-! Substochastic bounds from actual directed edge counts. The real
mass of a dart need not be integral, but must agree with that of its
reverse. Clearing denominators is therefore unnecessary. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Walk
open Finset Matrix Reflect
open scoped Classical

structure Network (V E L M : Type*) where
  lab : Labels V E L M
  mass : E → ℝ
  rev : E ≃ E
  back₁ : ∀ e, lab.src (rev e) = lab.dst e
  back₂ : ∀ e, lab.dst (rev e) = lab.src e
  back₃ : ∀ e, lab.edge (rev e) = lab.edge e
  back₄ : ∀ e, mass (rev e) = mass e
  nn : ∀ e, 0 ≤ mass e

variable {V E L M : Type*} [Fintype E] (G : Network V E L M)

def traffic (q : E → Prop) (x : V) :=
  ∑ e with G.lab.src e=x ∧ q e, G.mass e

def deg (x : V) := traffic G (fun _ => True) x
def scale (x : V) := Real.sqrt (deg G x)

structure Sparse (s ρ : ℝ) : Prop where
  pos : ∀ x, 0 < deg G x
  edgeSize : ∀ e, ((G.lab.edge e).card:ℝ) ≤ s
  tagSize : ∀ x, ((G.lab.tags x).card:ℝ) ≤ s
  edgeTraffic : ∀ i x, traffic G (fun e => i ∈ G.lab.edge e) x ≤ ρ*deg G x
  tagTraffic : ∀ i x, traffic G (fun e => i ∈ G.lab.tags (G.lab.dst e)) x ≤ ρ*deg G x

variable {s ρ : ℝ}

theorem scale_pos (h : Sparse G s ρ) (x : V) : 0 < scale G x :=
  Real.sqrt_pos_of_pos (h.pos x)

theorem scale_sq (h : Sparse G s ρ) (x : V) : scale G x * scale G x = deg G x :=
  (sq _).symm.trans (Real.sq_sqrt (h.pos x).le)

theorem sum_traffic [Fintype L] (h : Sparse G s ρ) (x : V) :
    ∑ i, traffic G (fun e => i ∈ G.lab.edge e) x ≤ s*deg G x := by
  simp only [traffic,deg,sum_filter]
  rw [Finset.sum_comm,Finset.mul_sum]
  apply sum_le_sum
  intro e _
  by_cases hx : G.lab.src e=x
  · simp only [hx,true_and,↓reduceIte,← sum_filter,sum_const,nsmul_eq_mul]
    have he : (univ.filter fun i => i ∈ G.lab.edge e) = G.lab.edge e := by ext; simp
    rw [he]
    exact mul_le_mul_of_nonneg_right (h.edgeSize e) (G.nn e)
  · simp [hx]

variable [DecidableEq V]

def coeff (e : E) := G.mass e / (scale G (G.lab.src e) * scale G (G.lab.dst e))
def piece (e : E) : Mat V := single (G.lab.src e) (G.lab.dst e) (coeff G e)

theorem piece_nn (h : Sparse G s ρ) (e : E) : Nonneg (piece G e) := by
  intro x y
  rw [piece,single_apply]
  split
  · exact div_nonneg (G.nn _) (mul_nonneg (scale_pos G h _).le (scale_pos G h _).le)
  · exact le_rfl

theorem piece_support (e : E) (x y : V) (hw : piece G e x y ≠ 0) :
    G.lab.src e=x ∧ G.lab.dst e=y := by
  rw [piece,single_apply] at hw
  by_contra hn
  simp [hn] at hw

theorem piece_swap (e : E) : (piece G e)ᵀ = piece G (G.rev e) := by
  ext x y
  simp only [transpose_apply,piece,single_apply,coeff,G.back₁,G.back₂,G.back₄]
  simp only [and_comm,mul_comm (scale G (G.lab.src e))]

variable [Fintype V]

omit [Fintype V] in
theorem adjacency_symm : (A (piece G))ᵀ=A (piece G) := by
  unfold A
  rw [Matrix.transpose_sum]
  exact Fintype.sum_equiv G.rev _ _ (piece_swap G)

omit [Fintype V] in
theorem part_symm (i : L) : (B G.lab (piece G) i)ᵀ=B G.lab (piece G) i := by
  unfold B trans
  rw [Matrix.transpose_sum]
  simp only [Finset.sum_filter]
  apply Fintype.sum_equiv G.rev
  intro e
  simp only [G.back₃,piece_swap]

theorem piece_row (h : Sparse G s ρ) (x : V) (e : E) :
    (piece G e *ᵥ scale G) x =
      if G.lab.src e=x then G.mass e / scale G x else 0 := by
  unfold Matrix.mulVec dotProduct
  by_cases hx : G.lab.src e=x
  · have hp := scale_pos G h x
    have hq := scale_pos G h (G.lab.dst e)
    simp only [piece,single_apply,hx,true_and,ite_mul,zero_mul,↓reduceIte,
      Finset.sum_ite_eq,mem_univ]
    unfold coeff
    rw [hx]
    field_simp
  · simp [piece,hx]

theorem trans_row (h : Sparse G s ρ) (q : E → Prop) (x : V) :
    (trans (piece G) q *ᵥ scale G) x = traffic G q x / scale G x := by
  unfold trans traffic
  rw [Matrix.sum_mulVec,Finset.sum_apply,sum_div]
  simp only [Finset.sum_filter,piece_row G h]
  apply sum_congr rfl
  intro e _
  by_cases hq : q e <;> by_cases hx : G.lab.src e=x <;> simp [hq,hx]

theorem adjacency_fix (h : Sparse G s ρ) : A (piece G) *ᵥ scale G = scale G := by
  funext x
  have hh := trans_row G h (fun _ => True) x
  change (trans (piece G) (fun _ => True) *ᵥ scale G) x = deg G x / scale G x at hh
  rw [← scale_sq G h x,mul_div_cancel_right₀ _ (scale_pos G h x).ne'] at hh
  simpa [trans,A] using hh

end Turaudit.Walk
