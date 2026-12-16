module

public import Audit.ComparePopular

/-! A finite maximal disjoint family gives a representative and a short code. Equality of codes goes through the representative; it never presumes that overlap itself is transitive. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Compare
open Finset Catalog
open scoped Classical
open Transport
variable {I J : Type} [Fintype I] [Fintype J] {A : I → Finset J} {b v : ℝ}

omit [Fintype I] in
theorem capacity (S : Finset I) (ha : Turaudit.Labels.apart A S)
    (hh : ∀ i, b ≤ ((A i).card:ℝ)) : (S.card:ℝ)*b ≤ size J := by
  have hd : (S : Set I).PairwiseDisjoint A := fun i hi j hj h => ha i hi j hj h
  have he := card_le_univ (S.biUnion A)
  rw [card_biUnion hd] at he
  have hu := (Nat.cast_le (α:=ℝ)).mpr he
  rw [Nat.cast_sum] at hu
  have hh' := sum_le_sum (s:=S) (fun i _ => hh i)
  rw [sum_const,nsmul_eq_mul] at hh'
  exact hh'.trans hu

abbrev Keys (v : ℝ) := Fin ⌊v⌋₊

theorem key_bound (hv : 0≤v) : size (Keys v) ≤ v := by
  unfold size Keys
  rw [Fintype.card_fin]
  exact Nat.floor_le hv

structure Cover (A : I → Finset J) (v : ℝ) where
  rep : I → I
  label : I → Keys v
  identify : ∀ i j, label i=label j → rep i=rep j
  overlap : ∀ i, ∃ z∈A i, z∈A (rep i)

theorem cover (A : I → Finset J) (hb : 0<b) (hh : ∀ i, b ≤ ((A i).card:ℝ))
    (hv : size J ≤ v*b) : Nonempty (Cover A v) := by
  obtain ⟨S,hs,h⟩ := Turaudit.Labels.maximal_cover A
    (fun x => card_pos.mp (by exact_mod_cast hb.trans_le (hh x)))
  have hx := (mul_le_mul_iff_left₀ hb).mp ((capacity S hs hh).trans hv)
  have hn : Fintype.card (↥S) ≤ ⌊v⌋₊ := by
    rw [Fintype.card_coe]
    exact Nat.le_floor hx
  choose r hr using h
  let k : ↥S ↪ Keys v := (Fintype.equivFin (↥S)).toEmbedding.trans (Fin.castLEEmb hn)
  refine ⟨fun i => (r i).val,fun i => k (r i),fun i j e => congrArg Subtype.val (k.injective e),?_⟩
  intro i
  obtain ⟨z,hz⟩ := hr i
  exact ⟨z,mem_inter.mp hz⟩

end Turaudit.Compare
