module

public import Audit.FibreCount
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.BigOperators

/-! Deterministic form of the colouring argument for blocking sets.
To force at most k specified colours, overwrite them and remember the
old values on these positions only. This works with arbitrary overlaps
between the requests attached to different configurations. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.FinCount
open Finset
open scoped Classical
variable {W C A : Type*} [Fintype W] [Fintype C] [Nonempty C]

def overwrite (B : Finset W) (f g : W → C) (x : W) := if x ∈ B then f x else g x

omit [Fintype W] [Fintype C] [Nonempty C] in
theorem remember (B : Finset W) (f : W → C) :
    Function.Injective (fun g : W → C => (overwrite B f g,fun x : ↥B => g x)) := by
  intro g h he
  obtain ⟨h₁,h₂⟩ := Prod.mk.inj he
  funext x
  by_cases hx : x ∈ B
  · exact congrFun h₂ ⟨x,hx⟩
  · simpa [overwrite,hx] using congrFun h₁ x

def localRequest (P : (W → C) → Prop) (k : ℕ) :=
  ∃ (B : Finset W) (f : W → C), B.card ≤ k ∧
    ∀ g : W → C, (∀ x ∈ B, g x=f x) → P g

theorem good_many {P : (W → C) → Prop} {k : ℕ} (hp : localRequest P k) :
    Fintype.card (W → C) ≤ (univ.filter P).card * Fintype.card C ^ k := by
  obtain ⟨B,f,hB,hf⟩ := hp
  let Q := (univ.filter P) ×ˢ (univ : Finset (↥B → C))
  have he : Fintype.card (W → C) ≤ Q.card := by
    rw [← card_univ]
    apply card_le_card_of_injOn _ _ (remember B f).injOn
    intro g _
    exact mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _,
      hf _ (fun x hx => by simp [overwrite,hx])⟩,mem_univ _⟩
  unfold Q at he
  rw [card_product,card_univ,show Fintype.card (↥B → C)=Fintype.card C^B.card by simp] at he
  exact he.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right Fintype.card_pos hB))

theorem colour (S : Finset A) (P : A → (W → C) → Prop) {k : ℕ}
    (hp : ∀ a ∈ S, localRequest (P a) k) :
    ∃ g : W → C, S.card ≤ (S.filter fun a => P a g).card * Fintype.card C ^ k := by
  let all := (univ : Finset (W → C))
  obtain ⟨g,_,hg⟩ := exists_max_image all (fun g => (S.filter fun a => P a g).card)
    univ_nonempty
  refine ⟨g,?_⟩
  have hc : 0 < all.card := card_pos.mpr univ_nonempty
  apply Nat.le_of_mul_le_mul_left _ hc
  calc
    all.card * S.card = ∑ _ ∈ S, Fintype.card (W → C) := by simp [all,mul_comm]
    _ ≤ ∑ a ∈ S, (all.filter (P a)).card * Fintype.card C ^ k :=
      sum_le_sum fun a ha => good_many (hp a ha)
    _ = (∑ h ∈ all, (S.filter fun a => P a h).card) * Fintype.card C ^ k := by
      rw [← sum_mul,← Count.exchange all S P]
    _ ≤ _ := by
      rw [← Nat.mul_assoc]
      exact Nat.mul_le_mul_right _ (sum_le_card_nsmul _ _ _ hg)

end Turaudit.FinCount
