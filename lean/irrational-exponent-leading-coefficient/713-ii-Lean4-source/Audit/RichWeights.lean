module

public import Audit.RichGraph
public import Audit.RichPrune

/-! Assign the reciprocal of the fibre size to every ordered pair. Its total mass is exactly the number of triples. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Rich
open Finset SimpleGraph Cubic
open scoped Classical
variable {W X Y : Type*} {T : Finset (Tri W)} {e : Pair W} {A B : Finset (Pair W)}

theorem choice_sum (S : Finset X) (L : X → Finset Y) (w : X × Y → ℝ) :
    ∑ p ∈ Pairing.choices S L, w p = ∑ x ∈ S, ∑ y ∈ L x, w (x,y) := by
  unfold Pairing.choices
  rw [sum_biUnion]
  · simp
  · intro a _ b _ hab
    exact Finset.disjoint_left.mpr (by
      rintro ⟨x,y⟩ hx hy
      exact hab ((mem_singleton.mp (mem_product.mp hx).1).symm.trans
        (mem_singleton.mp (mem_product.mp hy).1)))

theorem sum_expand (S : Finset X) (L : X → Finset Y) (w : X → ℝ) (B : Finset X) (f : X × Y → X)
    {k : ℕ} (hw : ∀ x, 0 ≤ w x) (hk : ∀ x ∈ S, k ≤ (L x).card)
    (hi : Set.InjOn f (Pairing.choices S L))
    (hm : ∀ x ∈ S, ∀ y ∈ L x, f (x,y) ∈ B ∧ w x = w (f (x,y))) :
    (k:ℝ)*(∑ x ∈ S, w x) ≤ ∑ x ∈ B, w x := by
  calc
    _ ≤ ∑ p ∈ Pairing.choices S L, w p.1 := by
      rw [choice_sum,mul_sum]
      apply sum_le_sum
      intro x hx
      simp only [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hk x hx)) (hw x)
    _ ≤ _ := by
      apply sum_le_sum_of_injOn f hi _ _ (fun x _ _ => hw x)
      · intro z hz
        obtain ⟨⟨x,y⟩,h,rfl⟩ := mem_image.mp hz
        obtain ⟨hx,hy⟩ := Pairing.mem_choices.mp h
        exact (hm x hx y hy).1
      · rintro ⟨x,y⟩ h
        obtain ⟨hx,hy⟩ := Pairing.mem_choices.mp h
        exact (hm x hx y hy).2.le

def mass (T : Finset (Tri W)) (A : Finset (Pair W)) := ∑ e ∈ A, cost T e

theorem nonneg (T : Finset (Tri W)) (e : Pair W) : 0 ≤ cost T e := by
  unfold cost
  positivity

theorem positive (h : e ∈ pairs T) : 0 < cost T e := by
  have ha : (FinCount.slice T label (edge e)).Nonempty :=
    ⟨e.1,FinCount.mem.mpr ⟨member h false,rfl⟩⟩
  exact div_pos one_pos (Nat.cast_pos.mpr (card_pos.mpr ha))

theorem total (T : Finset (Tri W)) : mass T (pairs T) = T.card := by
  have he : pairs T = Pairing.choices T (fun x => FinCount.slice T label (label x)) := by
    ext ⟨x,y⟩
    simp only [pairs,FinCount.twins_mem,Pairing.mem_choices,FinCount.mem,and_assoc,eq_comm]
  rw [mass,he,choice_sum]
  calc
    _ = ∑ _ ∈ T, (1:ℝ) := by
      apply sum_congr rfl
      intro x hx
      have hh : (FinCount.slice T label (label x)).Nonempty :=
        ⟨x,FinCount.mem.mpr ⟨hx,rfl⟩⟩
      have hp : 0 < ((FinCount.slice T label (label x)).card:ℝ) := Nat.cast_pos.mpr (card_pos.mpr hh)
      simp only [cost,edge,sum_const,nsmul_eq_mul,one_div,mul_inv_cancel₀ hp.ne']
    _ = _ := by simp

theorem mono (T : Finset (Tri W)) (h : A ⊆ B) : mass T A ≤ mass T B :=
  sum_le_sum_of_subset_of_nonneg h fun a _ _ => nonneg T a

theorem mass_cover (T : Finset (Tri W)) {C : Finset (Pair W)} (h : A ⊆ B ∪ C) :
    mass T A ≤ mass T B + mass T C := by
  refine (mono T h).trans ?_
  rw [mass,mass,mass,← sum_union_inter]
  exact le_add_of_nonneg_right (sum_nonneg fun a _ => nonneg T a)

end Turaudit.Rich
