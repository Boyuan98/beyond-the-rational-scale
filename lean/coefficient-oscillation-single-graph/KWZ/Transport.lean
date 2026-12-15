import KWZ.Rectangle

/-! Counting through partially defined injections by composing failure sets. -/

namespace KWZ.Stability
open Finset
open scoped Classical
noncomputable section

variable {X Y : Type*} [Fintype X] [Fintype Y]

lemma hits_le {p : X → Prop} {q : Y → Prop} (f : X → Y)
    (hf : ∀ x y, p x → p y → f x = f y → x = y) (hh : ∀ x, p x → q (f x)) :
    err (fun x => ¬p x) ≤ err (fun y => ¬q y) := by
  rw [hits_eq,hits_eq]
  have hi : Set.InjOn f (↑(univ.filter p)) := by
    intro a ha b hb hab
    exact hf a b (mem_filter.mp ha).2 (mem_filter.mp hb).2 hab
  rw [← card_image_of_injOn hi]
  apply card_le_card
  intro z hz
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hz
  exact mem_filter.mpr ⟨mem_univ _,hh a (mem_filter.mp ha).2⟩

lemma through {p : X → Prop} (q : Y → Prop) (f : X → Y)
    (hf : ∀ x y, p x → p y → f x = f y → x = y) :
    err (fun x => p x ∧ q (f x)) ≤ err p + err q := by
  let d := fun x => p x ∧ ¬q (f x)
  have h : err (fun x => ¬d x) ≤ err (fun y => ¬¬q y) :=
    hits_le (p := d) (q := fun y => ¬q y) f
      (fun x y hx hy => hf x y hx.1 hy.1) (fun _ h => h.2)
  simp only [not_not] at h
  apply le_trans (err_mono ?_) ((err_and p (fun x => ¬d x)).trans (Nat.add_le_add_left h _))
  rintro x ⟨hx,hd⟩
  exact ⟨hx,Classical.byContradiction (fun h => hd ⟨hx,h⟩)⟩

namespace Local
variable {K : Type*} (φ : X → K)

def lands (F : K → K) (x : X) : Prop := ∃ y, φ y = F (φ x)

def select (F : K → K) (x : X) : X :=
  if h : lands φ F x then h.choose else x

omit [Fintype X] in
lemma select_spec {F : K → K} {x : X} (h : lands φ F x) :
    φ (select φ F x) = F (φ x) := by
  rw [select,dif_pos h]
  exact h.choose_spec

omit [Fintype X] in
lemma select_inj (hi : Function.Injective φ) {F : K → K} (hf : Function.Injective F)
    (x y : X) (hx : lands φ F x) (hy : lands φ F y)
    (h : select φ F x = select φ F y) : x = y := by
  apply hi
  apply hf
  rw [← select_spec φ hx,← select_spec φ hy,h]

lemma lands_comp (hi : Function.Injective φ) (F G : K → K) (hf : Function.Injective F) :
    err (lands φ (G ∘ F)) ≤ err (lands φ F) + err (lands φ G) := by
  apply le_trans (err_mono ?_) (through (lands φ G) _ (select_inj φ hi hf))
  rintro x ⟨hx,⟨y,hy⟩⟩
  refine ⟨y,?_⟩
  rw [Function.comp_apply,← select_spec φ hx]
  exact hy

lemma lands_good (hi : Function.Injective φ) (F : K → K) (hf : Function.Injective F)
    (U : X → Prop) (h : err U + (err (lands φ F) + err U) < Fintype.card X) :
    ∃ x y, U x ∧ U y ∧ φ y = F (φ x) := by
  have he := through U _ (select_inj φ hi hf)
  have hb := (err_and U _).trans (Nat.add_le_add_left he _)
  obtain ⟨x,hx,hw,hy⟩ := err_some (hb.trans_lt h)
  exact ⟨x, _, hx,hy,select_spec _ hw⟩

end Local
end
end KWZ.Stability
