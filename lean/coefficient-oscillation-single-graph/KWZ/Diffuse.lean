import KWZ.Network

/-! # Passing the local estimates to the marked matrices -/
namespace KWZ.Walk
open Matrix Finset
open scoped Classical
noncomputable section

variable {V L E : Type*} [Fintype V] [Fintype E] [Fintype L]
  {w : Net V E} {v : V → Finset L} {l : E → Finset L} {s δ : ℝ}

omit [Fintype L] in
lemma Balanced.proj (hg : Balanced w v l s δ) (a : L) (x : V) :
    (matrix (scale w) w *ᵥ select v a *ᵥ scale w) x ≤ δ * scale w x := by
  have hu := hg.boundV a x
  let u := restricted w (fun _ y _ => a ∈ v y)
  have hx : (matrix (scale w) w *ᵥ select v a *ᵥ scale w) x =
      (matrix (scale w) u *ᵥ scale w) x := by
    unfold mulVec dotProduct
    apply sum_congr rfl
    intro y _
    change _ * ((select v a *ᵥ scale w) y) = _
    rw [select_vec]
    by_cases hy : a ∈ v y <;> simp [matrix,u,restricted,hy]
  rw [hx,matrix_vec _ hg.scale_pos,div_le_iff₀ (hg.scale_pos x),mul_assoc,← sq,hg.scale_eq]
  exact hu

lemma Balanced.local_marks [Nonempty V] (hg : Balanced w v l s δ) :
    LocalMarks (matrix (scale w) w) (select v) (marked (scale w) w l) (scale w) s δ := by
  refine ⟨⟨hg.normal,select_marks v hg.scale_pos hg.source,hg.edge_marks,hg.prob,hg.proj,?_⟩,
    ?_,?_,?_⟩
  · intro a i
    unfold marked
    rw [matrix_vec _ hg.scale_pos,div_le_iff₀ (hg.scale_pos i),mul_assoc,← sq,hg.scale_eq]
    exact hg.boundE a i
  · obtain ⟨x⟩ := ‹Nonempty V›
    exact (Nat.cast_nonneg _).trans (hg.source x)
  · intro a
    ext x y
    simp only [select,mul_diagonal,diagonal_mul,zero_apply]
    by_cases hx : a ∈ v x
    · by_cases hy : a ∈ v y
      · have hzero (e : E) : w x y e = 0 := by
          by_contra h'
          exact disjoint_left.mp (hg.localV x y e h') hx hy
        simp [matrix,hzero]
      · simp [hy]
    · simp [hx]
  · intro a
    ext x y
    simp only [select,diagonal_mul,zero_apply]
    by_cases hx : a ∈ v x
    · have hzero (e : E) : restricted w (fun _ _ e => a ∈ l e) x y e = 0 := by
        unfold restricted
        split
        · rename_i he
          by_contra h'
          exact disjoint_left.mp (hg.localE x y e h') hx he
        · rfl
      simp [marked,matrix,hzero]
    · simp [hx]

end
end KWZ.Walk
