module

public import Exact.Records

/-! The counting argument with the exact coefficient. All vertex sets live in the original graph. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Exact
open SimpleGraph Finset Core PlaneModel Filter Real
open scoped Classical

set_option exponentiation.threshold 50000
variable {k B n : ℕ} {θ ε : ℝ} {G : SimpleGraph (Fin n)}
namespace Atlas
variable (A : Atlas k B θ G)
theorem twice : 2*(A.kept.card:ℝ) ≤ 2*edges G + 2*(A.paid.card:ℝ) + A.extra.card := by
  have h : A.kept ∪ A.kept.image Prod.swap ⊆ ends G univ univ := by
    apply union_subset A.subset
    intro z hz
    obtain ⟨⟨x,y⟩,hx,rfl⟩ := mem_image.mp hz
    exact mem_ends.mpr ⟨mem_univ _,mem_univ _,(mem_ends.mp (A.subset hx)).2.2.symm⟩
  have he : ((ends G univ univ).card:ℝ)=2*edges G := (all_arcs G univ).trans (twice_edges G)
  have h₁ := (Nat.cast_le (α:=ℝ) |>.mpr (card_le_card h)).trans_eq he
  have h₂ : (A.kept ∩ A.kept.image Prod.swap).card ≤ A.paid.card + A.paid.card + A.extra.card :=
    (card_le_card A.agree).trans ((card_union_le _ _).trans (Nat.add_le_add_right
      ((card_union_le _ _).trans (Nat.add_le_add_left card_image_le _)) _))
  have h₂' := Nat.cast_le (α:=ℝ) |>.mpr h₂
  have h₃ := congrArg ((↑) : ℕ → ℝ) (card_union_add_card_inter A.kept (A.kept.image Prod.swap))
  rw [card_image_of_injective _ Prod.swap_injective] at h₃
  push_cast at h₂' h₃
  linarith only [h₁,h₂',h₃]

theorem extra_le (hn : 0<n) (hε : 0<ε)
    (hs : ∀ i j, (A.P i).d=(A.P j).d → (A.P i).shared (A.P j) ≤ ε*mass k n) :
    (A.extra.card:ℝ) ≤ (Fintype.card A.I:ℝ)^2*(ε*mass k n) := by
  have h (i j) : ((A.same i j).card:ℝ) ≤ ε*mass k n := by
    unfold same
    split
    · exact hs i j ‹_›
    rw [card_empty,Nat.cast_zero]
    exact (mul_pos hε (mass_pos k hn)).le
  have hb (i) : ((univ.biUnion (A.same i)).card:ℝ) ≤ Fintype.card A.I*(ε*mass k n) := by
    apply (Nat.cast_le.mpr card_biUnion_le).trans
    rw [Nat.cast_sum,←card_univ,← nsmul_eq_mul,←sum_const]
    exact sum_le_sum (fun j _ => h i j)
  unfold extra
  apply (Nat.cast_le.mpr card_biUnion_le).trans
  rw [Nat.cast_sum]
  have hl := sum_le_sum (s:=univ) (fun i _ => hb i)
  rw [sum_const,card_univ,nsmul_eq_mul,←mul_assoc,←sq] at hl
  exact hl

theorem paid_le (hk : 10^40<k) (hn : 0<n) :
    (A.paid.card:ℝ) ≤ coeff (alpha k)*mass k n + Fintype.card A.I*noise n := by
  let M := A.group false
  let L := A.side true
  let X := A.side false
  let F := fun i => ends (A.P i).H (A.S i) ((A.P i).T ∩ L)
  let a := alpha k
  have ha : 1<a := (alpha_bounds (show 119≤k by omega)).1
  have h (i) (hi : i∈M) : ((F i).card:ℝ) ≤ (A.S i).card*(L.card:ℝ)^(a-1)+noise n := by
    have hd : View k B n (margin θ) (A.P i).H (A.S i) (A.P i).T false :=
      (A.role.mp hi) ▸ (A.P i).plane
    apply (hd.bound hk hn (L:=(A.P i).T ∩ L) inter_subset_left).trans
    apply add_le_add_left
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.cast_le.mpr (card_le_card inter_subset_right))
        (sub_nonneg.mpr ha.le)) (by positivity)
  have hl := sum_le_sum h
  have hc : X.card = ∑ i∈M, (A.S i).card := card_biUnion (A.apart M)
  have hc' : (X.card:ℝ) = ∑ i∈M, ((A.S i).card:ℝ) := by exact_mod_cast hc
  have hx : (X.card:ℝ)+L.card≤n := by
    have h₁ := card_le_univ (X ∪ L)
    rw [card_union_of_disjoint A.sep_sides,Fintype.card_fin] at h₁
    exact_mod_cast h₁
  have h₁ := maximize ha (Nat.cast_nonneg _) (Nat.cast_nonneg _) hx
  have h₂ : (M.card:ℝ)*noise n ≤ Fintype.card A.I*noise n :=
    mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_univ _)) (by unfold noise;positivity)
  change ((M.biUnion F).card:ℝ) ≤ _
  apply (Nat.cast_le.mpr card_biUnion_le).trans
  rw [Nat.cast_sum]
  rw [sum_add_distrib,← sum_mul,← hc',sum_const,nsmul_eq_mul] at hl
  exact hl.trans (add_le_add h₁ h₂)

theorem total (hk : 10^40<k) (hn : 0<n) (hθ : 0<θ) (hε : 0<ε)
    (hs : ∀ i j, (A.P i).d=(A.P j).d → (A.P i).shared (A.P j) ≤ ε*mass k n) :
    (1-2*θ)*(edges G:ℝ) ≤ coeff (alpha k)*mass k n + θ*mass k n +
      (Fintype.card A.I:ℝ)*(dust n + noise n)+(Fintype.card A.I:ℝ)^2*(ε*mass k n) := by
  linarith only [A.twice,A.record hθ,A.paid_le hk hn,A.extra_le hn hε hs,Nat.cast_nonneg (α:=ℝ) A.extra.card]

end Atlas
end Turaudit.Exact
