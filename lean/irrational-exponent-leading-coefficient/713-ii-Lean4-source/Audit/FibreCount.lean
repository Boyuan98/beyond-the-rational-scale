module

public import Audit.FiniteMoments

/-! Finite accounting devices. The square counts ordered pairs including
the diagonal. No ambient finite type is needed. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.FinCount
open Finset
open scoped Classical
variable {A B C : Type*} {S : Finset A} {T : Finset B} {f : A → B} {d : ℕ}

def slice (S : Finset A) (f : A → B) (y : B) := S.filter fun x => f x=y

theorem mem {x : A} {y : B} : x ∈ slice S f y ↔ x ∈ S ∧ f x=y := mem_filter

theorem split (h : ∀ a ∈ S, f a ∈ T) : S.card = ∑ y ∈ T, (slice S f y).card := by
  have h' := sum_fiberwise_of_maps_to h (fun _ => (1:ℕ))
  simpa [slice] using h'.symm

theorem upper (h : ∀ a ∈ S, f a ∈ T) (hd : ∀ y ∈ T, (slice S f y).card ≤ d) :
    S.card ≤ T.card*d := by
  rw [split h]
  exact sum_le_card_nsmul _ _ _ hd

theorem varying (h : ∀ a ∈ S, f a ∈ T) (w : B → ℕ)
    (hd : ∀ y ∈ T, (slice S f y).card ≤ w y) : S.card ≤ ∑ y ∈ T, w y := by
  rw [split h]
  exact sum_le_sum hd

theorem average (h : ∀ a ∈ S, f a ∈ T) (hne : T.Nonempty) :
    ∃ y ∈ T, S.card ≤ T.card*(slice S f y).card := by
  obtain ⟨y,hy,hm⟩ := exists_max_image T (fun y => (slice S f y).card) hne
  exact ⟨y,hy,upper h hm⟩

def twins (S : Finset A) (f : A → B) :=
  (S ×ˢ S).filter fun e => f e.1 = f e.2

theorem twins_mem {x y : A} :
    (x,y) ∈ twins S f ↔ (x ∈ S ∧ y ∈ S) ∧ f x=f y := by
  simp only [twins,mem_filter,mem_product]

theorem twin_eq (y : B) :
    slice (twins S f) (f ∘ Prod.fst) y = slice S f y ×ˢ slice S f y := by
  ext ⟨a,b⟩
  simp only [mem,twins_mem,Function.comp_apply,mem_product]
  constructor
  · rintro ⟨⟨⟨ha,hb⟩,he⟩,hy⟩
    exact ⟨⟨ha,hy⟩,hb,he.symm.trans hy⟩
  · rintro ⟨⟨ha,h⟩,hb,h'⟩
    exact ⟨⟨⟨ha,hb⟩,h.trans h'.symm⟩,h⟩

theorem twin_count (h : ∀ a ∈ S, f a ∈ T) :
    (twins S f).card = ∑ y ∈ T, (slice S f y).card^2 := by
  have he : ∀ e ∈ twins S f, (f ∘ Prod.fst) e ∈ T := by
    rintro ⟨a,b⟩ hab
    exact h a (twins_mem.mp hab).1.1
  rw [split he]
  simp only [twin_eq,card_product,sq]

theorem sharing (h : ∀ a ∈ S, f a ∈ T) :
    S.card^2 ≤ T.card * (twins S f).card := by
  rw [twin_count h,split h]
  exact sq_sum_le_card_mul_sum_sq

theorem three_loss [DecidableEq A] {W R U V : Finset A} (h : W ⊆ R ∪ U ∪ V)
    (h₁ : R.card ≤ d) (h₂ : U.card ≤ d) (h₃ : V.card ≤ d) : W.card ≤ 3*d := by
  have ha := (card_le_card h).trans (card_union_le _ _)
  have hb := card_union_le R U
  omega

end Turaudit.FinCount
