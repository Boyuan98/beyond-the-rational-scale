module

public import Exact.PullScore

/-! A uniform bound for the points of any projective line. Only the pole of the punctured line is counted separately. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Exact
open Finset Matrix Vectors PlaneModel Project Local Projective PlaneField OrbitRows
open scoped Classical


variable {k n b : ℕ} {R I J : Type} [Field R] {x : I → Vec R} {j : J → Vec R}
def Sparse (x : I → Vec R) (B : ℕ) :=
  ∀ (l : Vec R), l≠0 → ∀ S : Finset I, (∀ i∈S, l ⬝ᵥ x i=0) → S.card≤B

namespace Pull
variable {τ : R ≃+* R} {V : Vec R ≃ₗ[R] Vec R}

theorem sparse (hk : Admissible k) (f : Param k n → ℤ) :
    ∃ B : ℕ, ∀ {R I : Type} [Field R] [Fintype R] {x : I → Vec R}
      {τ : R ≃+* R} {V : Vec R ≃ₗ[R] Vec R},
      τ^k=1 → (∃ z, τ z≠z) →
      Slice.Good (QE.up R ∘ (Int.castRingHom R ∘ f)) → Faithful x →
      (∀ i, Rel (point (coords V (x i))) (V.symm (x i))) →
      (∀ i r, Level.score (toSystem f) (Level.twist τ (coords V (x i))) =
        Level.score (toSystem f) (Level.twist τ (coords V (x r)))) →
      Sparse x (B*(Nat.card (fix τ))^(k-117)+1) := by
  obtain ⟨B,hB⟩ := SliceProj.grid k n (by have := hk.1;omega)
  refine ⟨B,?_⟩
  intro R I _ _ x τ V ho hz hg hx hp hs l hl S hS
  by_cases h₀ : 1<S.card
  swap
  · omega
  obtain ⟨i,hi,r,hr,hir⟩ := one_lt_card.mp h₀
  have hh (v : ↥(S.erase r)) : ∃ t : R, Rel (x i+t • x r) (x v.val) := by
    obtain ⟨hvr,hv⟩ := mem_erase.mp v.property
    exact RichLine.affine_chart (hx.1 i) (hx.1 r) (hx.1 v.val) hl
      (hir ∘ hx.2 i r) (hvr ∘ hx.2 v.val r) (hS i hi) (hS r hr) (hS v.val hv)
  choose t ht using hh
  have ht' : Function.Injective t := by
    intro a b e
    have hv := ht a
    rw [e] at hv
    exact Subtype.ext (hx.2 _ _ (hv.symm.trans (ht b)))
  let a := V.symm (x i)
  let b := V.symm (x r)
  have ha : a 2≠0 := by
    obtain ⟨s,hs',he⟩ := (hp i).symm
    change V.symm (x i) 2≠0
    rw [he]
    exact mul_ne_zero hs' one_ne_zero
  have hb : ∀ z : R, b ≠ z • a := by
    intro z he
    apply hir.symm
    apply hx.smul r i z
    apply V.symm.injective
    rw [map_smul]
    exact he
  let val := Level.score (toSystem f) (Level.twist τ (coords V (x i)))
  have he := hB R τ _ (RichLine.frame k τ a b) val (univ.image t) hk.2.1
    ho hz hg (RichLine.proper _ _ ha hb) (by
      intro z hz
      obtain ⟨v,_,rfl⟩ := mem_image.mp hz
      apply RichLine.lands τ f _ (hs v.val i)
      apply Rel.trans _ (hp v.val).symm
      obtain ⟨s,hs',he'⟩ := ht v
      refine ⟨s,hs',?_⟩
      rw [←map_smul V.symm s,←he',map_add,map_smul])
  rw [card_image_of_injective _ ht',card_univ,Fintype.card_coe,card_erase_of_mem hr] at he
  omega

end Pull
end Turaudit.Exact
