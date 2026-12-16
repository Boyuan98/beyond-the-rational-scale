module

public import Audit.ListChoice

/-! If an embedding of a finite field lands in any ambient field,
its image agrees with that of any other embedding of the same field.
The proof uses the polynomial X^q-X and does not assume the ambient
field itself is finite. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Select
open Finset Polynomial
open scoped Classical

variable {R E : Type*} [Field R] [Fintype R] [Field E]

theorem in_subfield (ι : R →+* E) {z : E} (hz : z^(Fintype.card R) = z) :
    ∃ x, ι x = z := by
  let Q : E[X] := X ^ Fintype.card R - X
  have hq := (Fintype.one_lt_card : 1 < Fintype.card R)
  have hn : Q ≠ 0 := X_pow_sub_X_ne_zero hq
  have he : Q.roots.toFinset = univ.image ι := by
    apply Eq.symm
    apply eq_of_subset_of_card_le
    · intro y hy
      obtain ⟨x,-,rfl⟩ := mem_image.mp hy
      rw [Multiset.mem_toFinset,mem_roots hn,IsRoot.def]
      simp [Q,← map_pow,FiniteField.pow_card]
    · rw [card_image_of_injective _ ι.injective,card_univ]
      apply (Multiset.toFinset_card_le _).trans
      exact (card_roots' Q).trans (natDegree_X_pow_sub_X hq).le
  have hmem : z ∈ Q.roots.toFinset := by
    rw [Multiset.mem_toFinset,mem_roots hn,IsRoot.def]
    simp [Q,hz]
  rw [he] at hmem
  simpa using hmem

theorem automorphism (ι f : R →+* E) : ∃ σ : R ≃+* R, ∀ x, ι (σ x) = f x := by
  have h : ∀ x, ∃ y, ι y = f x :=
    fun x => in_subfield ι (by rw [← map_pow,FiniteField.pow_card])
  choose g hg using h
  let σ : R →+* R :=
    { toFun := g
      map_zero' := ι.injective (by rw [hg,map_zero,map_zero])
      map_one' := ι.injective (by rw [hg,map_one,map_one])
      map_add' := by intro x y;apply ι.injective;rw [hg,map_add,map_add,hg,hg]
      map_mul' := by intro x y;apply ι.injective;rw [hg,map_mul,map_mul,hg,hg] }
  exact ⟨RingEquiv.ofBijective σ ⟨σ.injective,Finite.injective_iff_surjective.mp σ.injective⟩,hg⟩

end Turaudit.Select
