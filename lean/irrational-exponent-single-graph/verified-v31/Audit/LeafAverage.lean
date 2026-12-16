module

public import Audit.LeafKeys

/-! The diagonal of the second moment counts each observation exactly once. Average the other ordered pairs over the first entry of the companion, which is fixed for every test. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.LeafSupply
open SimpleGraph Finset Transport Boards Real Filter
open scoped Classical
open FinCount Pairing
variable {W : Type*} [Fintype W] {G : SimpleGraph W} {q K : ℕ} {s : UnitScale}
    {T : Tables s G q} {N h b₀ : ℝ} {A B P L F : Finset W} {x y z a b j : W}
variable {u v : Cell W} {e f : Leaf W} {J I : Finset (Leaf W)}

theorem ordered (T : Tables s G q) (A : Finset W) :
    (cells T A).card^2 ≤ (T.indices .C).card*((couples T A).card+(cells T A).card) := by
  have hf (u) (hu : u∈cells T A) : ink T u∈T.indices .C :=
    (Tables.roles (cell_iff.mp hu).2).2.2
  let D := (cells T A).image fun u => (u,u)
  have he : twins (cells T A) (ink T) ⊆ couples T A ∪ D := by
    rintro ⟨u,v⟩ hu
    by_cases h : u=v
    · subst v
      exact mem_union_right _ (on_image.mpr ⟨_,(twins_mem.mp hu).1.1,rfl⟩)
    exact mem_union_left _ (on_filter.mpr ⟨hu,h⟩)
  exact (sharing hf).trans (Nat.mul_le_mul_left _
    ((card_le_card he).trans ((card_union_le _ _).trans (Nat.add_le_add_left card_image_le _))))

theorem average_anchor (ha : (cells T A).Nonempty) :
    ∃ a∈T.indices .A, (cells T A).card^2 ≤
      (T.indices .C).card*((T.indices .A).card*(leaves T A a).card+(cells T A).card) := by
  obtain ⟨u,hu⟩ := ha
  have hh : (T.indices .A).Nonempty := ⟨_,(Tables.roles (cell_iff.mp hu).2).1⟩
  have hf (e) (he : e∈couples T A) : anchor e∈T.indices .A :=
    (Tables.roles (cell_iff.mp (couple_iff.mp he).1.2).2).1
  obtain ⟨a,ha,hc⟩ := average hf hh
  exact ⟨a,ha,(ordered T A).trans (Nat.mul_le_mul_left _ (Nat.add_le_add_right hc _))⟩

theorem cells_count (hb : Bounds N b₀ T) (ha : A ⊆ T.V) :
    (A.card:ℝ)*low N ≤ ((cells T A).card:ℝ) :=
  choice_ge fun x hx => hb.degree false x (ha hx)

theorem cells_upper (hb : Bounds N b₀ T) (ha : A ⊆ T.V) :
    ((cells T A).card:ℝ) ≤ (high N)^2 := by
  have hf : cells T A ⊆ T.indices .B ×ˢ T.indices .A := by
    intro u hu
    obtain ⟨hx,he⟩ := cell_iff.mp hu
    exact mem_product.mpr ⟨Tables.right (T.inside (ha hx)),(Tables.roles he).1⟩
  apply le_trans (Nat.cast_le.mpr (card_le_card hf))
  rw [card_product,Nat.cast_mul,sq]
  exact mul_le_mul (hb.index _) (hb.index _) (Nat.cast_nonneg _)
    ((Nat.cast_nonneg _).trans (hb.index .B))

end Turaudit.LeafSupply
