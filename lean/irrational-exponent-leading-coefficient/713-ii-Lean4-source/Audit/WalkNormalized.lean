module

public import Audit.WalkNetwork

/-! The normalized adjacency associated with a weighted multigraph
satisfies the trace hypotheses. Only local conditions remain. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Walk
open Finset Matrix Reflect
open scoped Classical
variable {V E L M : Type*} [Fintype E] [Fintype V] [DecidableEq V]
    (G : Network V E L M) {s ρ : ℝ}

theorem target_part (i : M) : A (piece G) * P G.lab i =
    trans (piece G) (fun e => i ∈ G.lab.tags (G.lab.dst e)) := by
  ext x y
  unfold P A trans
  rw [mul_diagonal,Matrix.sum_apply,Matrix.sum_apply,Finset.sum_filter,Finset.sum_mul]
  apply sum_congr rfl
  intro e _
  by_cases hw : piece G e x y = 0
  · simp [hw]
  have he := (piece_support G e x y hw).2
  by_cases hi : i ∈ G.lab.tags y <;> simp [he,hi]

variable [Fintype L] [Fintype M]

theorem normalize (h : Sparse G s ρ) : Certified G.lab (piece G) (scale G) s ρ := by
  refine ⟨piece_nn G h,piece_support G,scale_pos G h,adjacency_fix G h,
    adjacency_symm G,part_symm G,?_,?_,?_,?_⟩
  · intro x
    unfold B
    simp_rw [trans_row G h]
    rw [← sum_div,div_le_iff₀ (scale_pos G h x),_root_.mul_assoc,scale_sq G h]
    exact sum_traffic G h x
  · intro i x
    rw [B,trans_row G h,div_le_iff₀ (scale_pos G h x),_root_.mul_assoc,scale_sq G h]
    exact h.edgeTraffic i x
  · intro x
    simp [P,Matrix.mulVec,dotProduct,diagonal_apply,ite_mul]
    exact mul_le_mul_of_nonneg_right (h.tagSize x) (scale_pos G h x).le
  · intro i x
    rw [mulVec_mulVec,target_part,trans_row G h,div_le_iff₀ (scale_pos G h x),
      _root_.mul_assoc,scale_sq G h]
    exact h.tagTraffic i x

theorem sparse_walk [Nonempty V] (h : Sparse G s ρ) (hs : 0 ≤ s) (hr : 0 ≤ ρ)
    (n : ℕ) (small : (2*((2*(n+1):ℕ):ℝ)^2*(s*ρ))^(n+1)*(Fintype.card V:ℝ)<1) :
    Rain G.lab (2*(n+1)) := certified_walk (normalize G h) hs hr n small

end Turaudit.Walk
