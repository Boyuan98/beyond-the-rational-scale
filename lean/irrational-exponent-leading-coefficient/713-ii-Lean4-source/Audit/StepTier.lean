module

public import Audit.StepBucket

/-! Refine by (x,y)-multiplicity first, then the surviving C-support, then the witness support. This order works even if a later test had depended on C. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Steps
open Finset SimpleGraph Pairing Cubic Rect High
open scoped Classical
variable {W : Type*} {S : Finset (Step W)} {P d w : ℕ}

def atWit (u : Step W) := (u.q,u.i)
def atChoice (u : Step W) := (atWit u,u.c)

structure Levels (S : Finset (Step W)) (P d w : ℕ) : Prop where
  people : Uniform S Step.q Step.i P
  choices : Uniform S atWit Step.c d
  weight : Uniform S atChoice id w

theorem bins_mono {i j : ℕ} (h : i≤j) : bins i ≤ bins j :=
  Nat.succ_le_succ (Nat.log_mono_right h)

theorem levels (S : Finset (Step W)) :
    ∃ (T : Finset (Step W)) (P d w : ℕ), T ⊆ S ∧ 0<P ∧ 0<d ∧ 0<w ∧ Levels T P d w ∧
      S.card ≤ (bins S.card)^3*T.card := by
  obtain ⟨S₁,w,h₁,hw,hw',hc₁⟩ := classify S atChoice id
  obtain ⟨S₂,d,h₂,hd,hd',hc₂⟩ := classify S₁ atWit Step.c
  obtain ⟨S₃,P,h₃,hP,hP',hc₃⟩ := classify S₂ Step.q Step.i
  have h₄ : Whole S₁ S₂ atChoice := h₂.refine (fun _ _ h => (Prod.mk.inj h).1)
  have h₅ : Whole S₂ S₃ atWit := h₃.refine (fun _ _ h => (Prod.mk.inj h).1)
  have h₆ : Whole S₂ S₃ atChoice := h₅.refine (fun _ _ h => (Prod.mk.inj h).1)
  refine ⟨S₃,P,d,w,h₃.sub.trans (h₂.sub.trans h₁.sub),hP,hd,hw,
    ⟨hP',hd'.restrict h₅,(hw'.restrict h₄).restrict h₆⟩,?_⟩
  have hb₁ := bins_mono (card_le_card h₁.sub)
  have hb₂ := bins_mono (card_le_card (h₂.sub.trans h₁.sub))
  calc
    _ ≤ bins S.card*S₁.card := hc₁
    _ ≤ bins S.card*(bins S₁.card*S₂.card) := Nat.mul_le_mul_left _ hc₂
    _ ≤ bins S.card*(bins S.card*(bins S.card*S₃.card)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul hb₁ (hc₃.trans (Nat.mul_le_mul_right _ hb₂)))
    _ = _ := by ring

theorem mass_above {X Y Z : Type*} {A : Finset X} {f : X → Y} {g : X → Z}
    (h : Uniform A f g P) {x : X} (hx : x ∈ A)
    (hl : ∀ z ∈ children A f g (f x), d ≤ w*(FinCount.slice (FinCount.slice A f (f x)) g z).card) :
    P*d ≤ 2*w*(FinCount.slice A f (f x)).card := by
  let Q := children A f g (f x)
  let T := FinCount.slice A f (f x)
  have hm : ∀ y ∈ T, g y ∈ Q := fun y hy => mem_image_of_mem _ hy
  calc
    _ ≤ 2*(Q.card*d) := by rw [← mul_assoc]; exact Nat.mul_le_mul_right _ (h x hx).2
    _ = 2*∑ _ ∈ Q, d := by simp
    _ ≤ 2*∑ z ∈ Q, w*(FinCount.slice T g z).card := Nat.mul_le_mul_left _ (sum_le_sum hl)
    _ = _ := by rw [← mul_sum,← FinCount.split hm,mul_assoc]

end Turaudit.Steps
