module

public import Exact.SliceProj

/-! A one-coordinate version of the conjugate grid using the inverse Vandermonde map. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Exact
open Finset Matrix OrbitRows Freedom Slice PlaneField
open scoped Classical


namespace SliceProj
variable {k n : ℕ} {R K : Type} [Field R] [Field K] {τ : R ≃+* R}

theorem chart [Fintype R] (hk : k.Prime) (ho : τ^k=1) (hz : ∃ z, τ z ≠ z)
    (g : R →+* K) :
    ∃ (A : Matrix (Fin k) (Fin k) K) (E : Finset K) (w : R → Fin k → K),
      Function.Injective w ∧ E.card=Nat.card (fix τ) ∧ 0 < E.card ∧
      (∀ t i, w t i∈E) ∧
        ∀ t, A.mulVec (g ∘ Perturb.conjugate k τ t)=w t := by
  let : Fintype (fix τ) := Fintype.ofFinite _
  obtain ⟨z,hz⟩ := hz
  choose c hc using (FieldGrid.basis hk ho hz).2
  let v := g ∘ Perturb.conjugate k τ z
  let f : fix τ → K := fun x => g x.val
  let w := fun (t : R) (i : Fin k) => f (c t i)
  have hf : Function.Injective f := g.injective.comp Subtype.val_injective
  have hw : Function.Injective w := by
    intro s t he
    have hh : c s = c t := funext fun i => hf (congrFun he i)
    rw [←hc s,←hc t,hh]
  have hu := FieldGrid.unit (g.injective.comp (Perturb.distinct hk ho hz))
  obtain ⟨A,hA⟩ := hu.exists_left_inv
  refine ⟨A,univ.image f,w,hw,?_,?_,fun _ _ => mem_image_of_mem f (mem_univ _),?_⟩
  · rw [card_image_of_injective _ hf,card_univ,Nat.card_eq_fintype_card]
  · rw [card_image_of_injective _ hf,card_univ];exact Fintype.card_pos
  intro t
  have ht : (vandermonde v).mulVec (w t)=g ∘ Perturb.conjugate k τ t := by
    funext j
    exact (FieldGrid.lift_eval g z (c t) j).trans (by rw [hc];rfl)
  rw [←ht,mulVec_mulVec,show A * vandermonde v=1 from hA,one_mulVec]

theorem grid (k n : ℕ) (hk : 117 ≤ k) :
    ∃ B : ℕ, ∀ (R : Type) [Field R] [Fintype R] (τ : R ≃+* R)
      (a : Param k n → R) (b : Frame k R) (t : Fin 117 → R)
      (S : Finset R), k.Prime → τ^k=1 → (∃ z, τ z≠z) →
      Good (QE.up R ∘ a) → Proper b →
      (∀ z∈S, Lands a b t (Perturb.conjugate k τ z)) →
      S.card ≤ B*(Nat.card (fix τ))^(k-117) := by
  obtain ⟨B,hB⟩ := estimate k n hk
  refine ⟨B,?_⟩
  intro R _ _ τ a b t S hp ho hz hg hb hs
  let g := QE.up R
  obtain ⟨A,E,w,hw,he,he',hm,hA⟩ := chart hp ho hz g
  rw [←he,← card_image_of_injective S hw]
  apply hB _ (g ∘ a) (g ∘ b) (g ∘ t) A E _ hg (hb.map g) he'
  · intro z hz
    obtain ⟨x,_,rfl⟩ := mem_image.mp hz
    exact hm x
  intro z hz
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
  exact ⟨_,(hs x hx).map g,hA x⟩

end SliceProj
end Turaudit.Exact
