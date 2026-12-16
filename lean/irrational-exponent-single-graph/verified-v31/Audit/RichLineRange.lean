module

public import Audit.RichLineChart

/-! Injectivity on the punctured line uses only faithfulness of the named representatives. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.RichLine
open Finset Matrix Vectors PlaneModel Project Local
open scoped Classical
variable {k : ℕ} {R I J : Type} [Field R] [Fintype R] [Fintype I] [Fintype J]
    {x : I → Vec R} {j : J → Vec R} {l : J}

theorem parameters (hx : Faithful x) (hj : Faithful j) (h : Rich k x j l) :
    ∃ (i r : I) (V : Finset R), i≠r ∧ (Fintype.card R:ℝ)^(beta k)≤V.card ∧
      ∀ t∈V, ∃ v : I, Rel (x i+t • x r) (x v) := by
  let S := univ.filter fun i => j l ⬝ᵥ x i=0
  have hc : (Fintype.card R:ℝ)^(beta k)+1≤S.card := h.2.2
  have h₀ : 1<S.card := by
    have he : 0<(Fintype.card R:ℝ)^(beta k) := by positivity
    exact_mod_cast (show (1:ℝ)<S.card from by linarith)
  obtain ⟨i,hi,r,hr,hir⟩ := one_lt_card.mp h₀
  have hh (v : ↥(S.erase r)) : ∃ t : R, Rel (x i+t • x r) (x v.val) := by
    obtain ⟨hvr,hv⟩ := mem_erase.mp v.property
    exact affine_chart (hx.1 i) (hx.1 r) (hx.1 v.val) (hj.1 l)
      (hir ∘ hx.2 i r) (hvr ∘ hx.2 v.val r)
      (mem_filter.mp hi).2 (mem_filter.mp hr).2 (mem_filter.mp hv).2
  choose t ht using hh
  have ht' : Function.Injective t := by
    intro a b e
    have hv := ht a
    rw [e] at hv
    exact Subtype.ext (hx.2 _ _ (hv.symm.trans (ht b)))
  refine ⟨i,r,univ.image t,hir,?_,?_⟩
  · rw [card_image_of_injective _ ht',card_univ,Fintype.card_coe,card_erase_of_mem hr,
      Nat.cast_sub h₀.le,Nat.cast_one]
    linarith
  intro t' he
  obtain ⟨v,_,rfl⟩ := mem_image.mp he
  exact ⟨v.val,ht v⟩

end Turaudit.RichLine
