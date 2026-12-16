module

public import Audit.LocalTracks

/-! A tracked value on a set with more than the square root of the field size extends to a single automorphism, with cost eighteen if each original value costs one. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Local
open Finset Symbols
open scoped Classical
variable {Ω : Type*} {Γ : Set (Ω → Prop)} {u v b : ℕ}
    {L : Type} [Field L] {K : Ω → Type} [∀ ω, Field (K ω)]
    {θ : ∀ ω, L → K ω} {σ : ∀ ω, K ω ≃+* K ω}
variable [Fintype L] (g : Fields Γ θ)
include g

theorem automorphism (hc : Cons Γ b) (hb : 3*u+3≤b)
    (h : ∀ x, ∃ y, Tracks Γ θ σ u x y) :
    ∃ e : L ≃+* L, ∀ x, Tracks Γ θ σ u x (e x) := by
  choose f hf using h
  have hi : Function.Injective f := by
    intro x y he
    have hx := hf x
    rw [he] at hx
    exact Tracks.preimage g hx (hf y) hc (by omega)
  let e : L ≃ L := Equiv.ofBijective f (⟨hi,Finite.surjective_of_injective hi⟩)
  exact ⟨⟨e,fun x y => Tracks.unique g (hf _) (Tracks.mul g (hf x) (hf y)) hc (by omega),
    fun x y => Tracks.unique g (hf _) (Tracks.add g (hf x) (hf y)) hc (by omega)⟩,hf⟩

theorem from_subset (hc : Cons Γ b) (hb : 57≤b)
    {S : Finset L} (hs : Fintype.card L < S.card^2)
    (f : S → L) (h : ∀ x : S, Tracks Γ θ σ 1 x.val (f x)) :
    ∃ e : L ≃+* L, (∀ x, Tracks Γ θ σ 18 x (e x)) ∧ ∀ x : S, e x.val=f x := by
  have hi : Function.Injective f := by
    intro x y he
    have hx := h x
    rw [he] at hx
    exact Subtype.ext (Tracks.preimage g hx (h y) hc (by omega))
  have hw : ∀ y, ∃ z, Tracks Γ θ σ 18 y z := by
    intro y
    obtain ⟨z,x₁,x₂,x₃,x₄,_,_,rfl,rfl⟩ := Select.retrieve hs f hi y
    exact ⟨_,Tracks.div g (Tracks.sub g (h x₂) (h x₁)) (Tracks.sub g (h x₃) (h x₄))⟩
  obtain ⟨e,he⟩ := automorphism g hc hb hw
  exact ⟨e,he,fun x => Tracks.unique g (he _) (h x) hc (by omega)⟩

end Turaudit.Local
