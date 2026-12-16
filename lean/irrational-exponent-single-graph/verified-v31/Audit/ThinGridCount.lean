module

public import Audit.ThinGridSplit

/-! A factor paid per ambient coordinate suffices for all dimensions. Keeping the field-size factor on the left gives a uniform induction down to dimension zero. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.ThinGrid
open Finset MvPolynomial
open scoped Classical
variable {K I : Type} [Field K] {n d D : ℕ}
variable [Infinite K] {E : Finset K}

theorem estimate (he : 0<E.card) {S : Finset (Fin n → K)}
    (hs : ∀ z∈S, ∀ i, z i∈E) (h : Narrow S d D) :
    E.card*S.card ≤ (D+1)^n*E.card^d := by
  induction n generalizing d with
  | zero =>
    cases d with
    | zero => simp [empty h]
    | succ d =>
      have hh : S.card≤1 := card_le_one.mpr (fun _ _ _ _ => Subsingleton.elim _ _)
      rw [pow_zero,one_mul,pow_succ]
      exact (Nat.mul_le_mul_left _ hh).trans (by
        rw [mul_one]
        exact Nat.le_mul_of_pos_left _ (pow_pos he _))
  | succ n ih =>
    cases d with
    | zero => simp [empty h]
    | succ d =>
      have ht : ∀ z∈S.image drop, ∀ i, z i∈E := by
        intro z hz i
        obtain ⟨v,hv,rfl⟩ := mem_image.mp hz
        exact hs v hv _
      have h₁ := ih ht (small h)
      have h₂ := ih (fun z hz => ht z (mem_filter.mp hz).1) (large h)
      calc
        _ ≤ _ := Nat.mul_le_mul_left _ (count hs D)
        _ = D*(E.card*(S.image drop).card)+E.card*(E.card*(wide S D).card) := by ring
        _ ≤ _ := Nat.add_le_add (Nat.mul_le_mul_left D h₁) (Nat.mul_le_mul_left E.card h₂)
        _ = _ := by ring

theorem bound [Fintype I] (he : 0<E.card) {S : Finset (I → K)}
    (hs : ∀ z∈S, ∀ i, z i∈E) (h : Narrow S d D) (hd : 0<d) :
    S.card ≤ (D+1)^Fintype.card I*E.card^(d-1) := by
  let f := (Fintype.equivFin I).symm
  let g := fun z : I → K => z ∘ f
  have hg : Function.Injective g := fun _ _ hh => f.surjective.injective_comp_right hh
  have hv : Narrow (S.image g) d D := by
    intro π
    obtain ⟨p,hp,ht,hh⟩ := h (f ∘ π)
    refine ⟨p,hp,ht,?_⟩
    intro z hz
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hz
    exact hh v hv
  have ht : ∀ z∈S.image g, ∀ i, z i∈E := by
    intro z hz i
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hz
    exact hs v hv _
  have hh := estimate he ht hv
  rw [card_image_of_injective _ hg] at hh
  apply Nat.le_of_mul_le_mul_left _ he
  convert hh using 1
  conv_rhs => rw [←Nat.sub_add_cancel hd,pow_succ]
  ring

end Turaudit.ThinGrid
