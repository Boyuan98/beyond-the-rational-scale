module

public import Exact.Atlas

/-! Bookkeeping of directed edges. Both directions of an unordered edge must agree on its two roles, except on the union of the explicitly charged cuts. -/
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
def group (d : Bool) := univ.filter (fun i => (A.P i).d=d)
def side (d : Bool) := (A.group d).biUnion A.S
def strip (i : A.I) := ends (A.P i).H (A.S i) (A.P i).T
def kept := univ.biUnion A.strip
def paid := (A.group false).biUnion (fun i => ends (A.P i).H (A.S i) ((A.P i).T ∩ A.side true))
def same (i j : A.I) : Finset (Fin n × Fin n) :=
  if (A.P i).d=(A.P j).d then ends ((A.P i).H ⊓ (A.P j).H)
    (A.S i ∩ (A.P j).T) (A.S j ∩ (A.P i).T) else ∅
def extra := univ.biUnion (fun i => univ.biUnion (A.same i))

theorem role {d : Bool} {i : A.I} : i ∈ A.group d ↔ (A.P i).d=d := by simp [group]

theorem sep_sides : Disjoint (A.side false) (A.side true) := by
  apply Finset.disjoint_left.mpr
  intro x h h'
  obtain ⟨i,hi,hx⟩ := mem_biUnion.mp h
  obtain ⟨j,hj,hy⟩ := mem_biUnion.mp h'
  have hn : i≠j := by
    rintro rfl
    exact Bool.false_ne_true ((A.role.mp hi).symm.trans (A.role.mp hj))
  exact Finset.disjoint_left.mp (A.sep i j hn) hx hy

theorem sep_strips : (Set.univ : Set A.I).PairwiseDisjoint A.strip := by
  intro i _ j _ h
  apply Finset.disjoint_left.mpr
  rintro ⟨x,y⟩ hx hy
  exact Finset.disjoint_left.mp (A.sep i j h) (mem_ends.mp hx).1 (mem_ends.mp hy).1

theorem record (hθ : 0<θ) :
    2*(1-θ)*(edges G:ℝ) ≤ (A.kept.card:ℝ)+Fintype.card A.I*dust n+θ*mass k n := by
  have he : (↑(univ : Finset A.I) : Set A.I).PairwiseDisjoint A.strip := by
    rw [coe_univ];exact A.sep_strips
  have h₁ : (1-θ)*vol G (univ.biUnion A.S) ≤ (A.kept.card:ℝ)+Fintype.card A.I*dust n := by
    rw [kept,card_biUnion he,Nat.cast_sum,vol,sum_biUnion (A.apart _),mul_sum]
    have hr := sum_le_sum (s:=univ) (fun i _ => (A.P i).kept)
    rw [sum_add_distrib,sum_const,card_univ,nsmul_eq_mul] at hr
    exact hr
  have h₂ : vol G univ=vol G (univ.biUnion A.S)+vol G (univ \ univ.biUnion A.S) := by
    unfold vol
    rw [add_comm,sum_sdiff (subset_univ _)]
  rw [twice_edges] at h₂
  have h₃ : (1-θ)*vol G (univ \ univ.biUnion A.S) ≤ θ*mass k n :=
    (mul_le_of_le_one_left (vol_nonneg _ _) (by linarith)).trans A.rest
  rw [mul_comm (2:ℝ),mul_assoc,h₂,mul_add]
  exact add_le_add h₁ h₃

theorem subset : A.kept ⊆ ends G univ univ := by
  rintro ⟨x,y⟩ h
  obtain ⟨i,_,hi⟩ := mem_biUnion.mp h
  exact mem_ends.mpr ⟨mem_univ _,mem_univ _,(A.P i).sub (mem_ends.mp hi).2.2⟩

theorem agree : A.kept ∩ A.kept.image Prod.swap ⊆ (A.paid ∪ A.paid.image Prod.swap) ∪ A.extra := by
  rintro ⟨x,y⟩ h
  obtain ⟨hx,hy⟩ := mem_inter.mp h
  obtain ⟨⟨a,b⟩,hy',he⟩ := mem_image.mp hy
  change (b,a)=(x,y) at he
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
  obtain ⟨i,_,hi⟩ := mem_biUnion.mp hx
  obtain ⟨j,_,hj⟩ := mem_biUnion.mp hy'
  obtain ⟨h₁,h₂,h₃⟩ := mem_ends.mp hi
  obtain ⟨h₄,h₅,h₆⟩ := mem_ends.mp hj
  by_cases hh : (A.P i).d=(A.P j).d
  · apply mem_union_right
    apply mem_biUnion.mpr
    refine ⟨i,mem_univ _,mem_biUnion.mpr ⟨j,mem_univ _,?_⟩⟩
    rw [same,ite_eq_left hh]
    exact mem_ends.mpr ⟨mem_inter.mpr ⟨h₁,h₅⟩,mem_inter.mpr ⟨h₄,h₂⟩,h₃,h₆.symm⟩
  apply mem_union_left
  cases hk : (A.P i).d
  · have ht : (A.P j).d=true := by grind
    exact mem_union_left _ (mem_biUnion.mpr ⟨i,A.role.mpr hk,mem_ends.mpr ⟨h₁,
      mem_inter.mpr ⟨h₂,mem_biUnion.mpr ⟨j,A.role.mpr ht,h₄⟩⟩,h₃⟩⟩)
  have ht : (A.P j).d=false := by grind
  exact mem_union_right _ (mem_image.mpr ⟨(a,b),mem_biUnion.mpr ⟨j,A.role.mpr ht,
    mem_ends.mpr ⟨h₄,mem_inter.mpr ⟨h₅,mem_biUnion.mpr ⟨i,A.role.mpr hk,h₁⟩⟩,h₆⟩⟩,rfl⟩)

end Atlas
end Turaudit.Exact
