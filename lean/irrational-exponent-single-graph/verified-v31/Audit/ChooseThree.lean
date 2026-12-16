module

public import Audit.FailureCuts

/-! Choose the three extra bases in order. No independence is assumed
after enforcing distinctness. At least q choices remain at each stage. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Low
open Finset Pairing
open scoped Classical

theorem choices_ge {A B : Type*} {q r : ℕ} (S : Finset A) (T : A → Finset B)
    (hs : q ≤ S.card) (ht : ∀ a ∈ S, r ≤ (T a).card) :
    q*r ≤ (choices S T).card := by
  rw [card_choices]
  calc
    _ ≤ S.card*r := Nat.mul_le_mul_right _ hs
    _ = ∑ _ ∈ S, r := by simp
    _ ≤ _ := sum_le_sum ht

variable {W : Type*} {q : ℕ}

theorem erase_leaves [DecidableEq W] (w : W) (S : Finset W) :
    S.card ≤ (S.erase w).card+1 := by
  by_cases h : w ∈ S
  · rw [card_erase_add_one h]
  · rw [erase_eq_of_notMem h]
    omega

def list3 (p : W × W × W) : Frame W
  | none => p.1
  | some false => p.2.1
  | some true => p.2.2

theorem list_inj : Function.Injective (list3 (W:=W)) := by
  intro p q h
  exact Prod.ext (congrFun h none) (Prod.ext (congrFun h (some false)) (congrFun h (some true)))

def draws (S : Option Bool → Finset W) :=
  choices (S none) fun x => choices ((S (some false)).erase x) fun y =>
    ((S (some true)).erase x).erase y

theorem draws_size {S : Option Bool → Finset W} (h : ∀ b, q+2 ≤ (S b).card) :
    q^3 ≤ (draws S).card := by
  rw [show q^3=q*(q*q) from by ring]
  apply choices_ge _ _ (by have := h none;omega)
  intro x _
  apply choices_ge
  · have := erase_leaves x (S (some false))
    have := h (some false)
    omega
  intro y _
  have h₀ := h (some true)
  have h₁ := erase_leaves x (S (some true))
  have h₂ := erase_leaves y ((S (some true)).erase x)
  omega

theorem draws_ok {S : Option Bool → Finset W} {p : W × W × W} (h : p ∈ draws S) :
    Function.Injective (list3 p) ∧ ∀ a, list3 p a ∈ S a := by
  rcases p with ⟨x,y,z⟩
  obtain ⟨hx,hu⟩ := mem_choices.mp h
  obtain ⟨hy,hz⟩ := mem_choices.mp hu
  obtain ⟨hyx,hy'⟩ := mem_erase.mp hy
  obtain ⟨hzy,hz₀⟩ := mem_erase.mp hz
  obtain ⟨hzx,hz'⟩ := mem_erase.mp hz₀
  constructor
  · rintro (_|(_|_)) (_|(_|_)) <;>
      simp [list3,hyx,hzx,hzy,hyx.symm,hzx.symm,hzy.symm]
  · rintro (_|(_|_)) <;> assumption

theorem choose_bases [Fintype W] {S : Option Bool → Finset W}
    (h : ∀ b, q+2 ≤ (S b).card) {T : Finset (Frame W)}
    (ht : ∀ A, Function.Injective A → (∀ a, A a ∈ S a) → A ∈ T) :
    q^3 ≤ T.card := by
  apply le_trans (draws_size h)
  exact card_le_card_of_injOn list3
    (fun _ hp => ht _ (draws_ok hp).1 (draws_ok hp).2) list_inj.injOn

end Turaudit.Low
