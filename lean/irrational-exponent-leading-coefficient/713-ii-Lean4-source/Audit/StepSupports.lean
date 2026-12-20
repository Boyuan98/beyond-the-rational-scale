module

public import Audit.StepLimits

/-! The counts P and d are the sizes of supported fibres. A prescribed pole, witness and C cost at most p² steps. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Steps
open Finset SimpleGraph Pairing Cubic Rect High
open scoped Classical
variable {W : Type*} [Fintype W] {D : Board W W} {S : Finset (Step W)} {P d w : ℕ}
    {g B : ℕ} {Γ : Finset (Square W)} {L : W → W → Finset (W × W)}

omit [Fintype W] in
theorem heads_le {X Y Z : Type*} [DecidableEq Y] [DecidableEq Z] {f : X → Y} {g : X → Z} {A : Finset X}
    (h : Uniform A f g d) : (A.image (fun u => (f u,g u))).card ≤ (A.image f).card*d := by
  apply le_trans _ (show (choices (A.image f) (children A f g)).card ≤ _ from
    choices_le (fun y _ => h.upper y))
  apply card_le_card
  intro q hq
  obtain ⟨u,hu,rfl⟩ := mem_image.mp hq
  exact mem_choices.mpr ⟨mem_image_of_mem _ hu,child _ _ hu⟩

theorem pole_count (hc : Cyclic D Γ L B g) (ha : ∀ u ∈ S, Action L u) :
    (S.image Step.q).card ≤ (frames D).card*D.u^2 := by
  have hh : (S.image Step.q).card ≤ (poles D).card := by
    apply card_le_card_of_injOn coords _ coord_inj.injOn
    intro q hq
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hq
    exact in_pole hc (ha _ hu)
  apply hh.trans
  apply choices_le
  intro p _
  rw [card_product,sq]
  exact Nat.mul_le_mul (D.width _) (D.width _)

theorem choice_count (hc : Cyclic D Γ L B g) (ha : ∀ u ∈ S, Action L u)
    (q : (Colour.Tuple W W × W) × W) :
    (FinCount.slice S atChoice q).card ≤ D.p^2 := by
  let X := short D q.1.2 q.1.1.A
  let Y := short D q.1.2 q.1.1.B
  apply le_trans _ (show (X ×ˢ Y).card ≤ D.p^2 by
    rw [card_product,sq]; exact Nat.mul_le_mul (short_le _ _ _) (short_le _ _ _))
  apply card_le_card_of_injOn (fun u => (u.x,u.y))
  · intro u hu
    obtain ⟨hx,rfl⟩ := FinCount.mem.mp hu
    exact mem_product.mpr ⟨hc.line _ _ _ _ (ha _ hx (some false)),
      hc.line _ _ _ _ (ha _ hx (some true))⟩
  · rintro ⟨q,i,c,x,y⟩ h ⟨q',i',c',x',y'⟩ h' he
    have hh := (FinCount.mem.mp h).2.trans (FinCount.mem.mp h').2.symm
    simp only [atChoice,atWit,Prod.mk.injEq] at hh he
    obtain ⟨⟨rfl,rfl⟩,rfl⟩ := hh
    obtain ⟨rfl,rfl⟩ := he
    rfl

theorem second_limit (hc : Cyclic D Γ L B g) (ha : ∀ u ∈ S, Action L u)
    (h : Levels S P d w) :
    S.card ≤ (frames D).card*D.u^2*P*d*D.p^2 := by
  have h₁ : (S.image atWit).card ≤ (frames D).card*D.u^2*P :=
    (heads_le h.people).trans (Nat.mul_le_mul_right _ (pole_count hc ha))
  have h₂ : (S.image atChoice).card ≤ (frames D).card*D.u^2*P*d :=
    (heads_le h.choices).trans (Nat.mul_le_mul_right _ h₁)
  exact (FinCount.upper (fun _ hu => mem_image_of_mem atChoice hu)
    (fun q _ => choice_count hc ha q)).trans (Nat.mul_le_mul_right _ h₂)

theorem witness_le (hc : Cyclic D Γ L B g) (ha : ∀ u ∈ S, Action L u)
    (h : Levels S P d w) (hn : S.Nonempty) : P ≤ 2*D.u := by
  obtain ⟨u,hu⟩ := hn
  have hh : children S Step.q Step.i u.q ⊆ D.N u.q.v := by
    intro i hi
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hi
    obtain ⟨hv,he⟩ := FinCount.mem.mp hv
    rw [← he]
    exact hc.witness _ _ _ _ (ha _ hv none)
  exact (h.people _ hu).2.trans (Nat.mul_le_mul_left _ ((card_le_card hh).trans (D.width _)))

end Turaudit.Steps
