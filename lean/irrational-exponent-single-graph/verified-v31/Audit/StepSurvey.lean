module

public import Audit.StepReference

/-! The two half-edges live in the specified step fibres. Projection of the surviving pairs therefore gives precisely the support and multiplicity bounds needed in the reversal. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Steps
open Finset SimpleGraph Pairing Cubic Rect High
open scoped Classical
variable {W X Y Z : Type*} {S : Finset (Step W)} {P d w : ℕ}
    {q : Colour.Tuple W W}

theorem Uniform.upper {A : Finset X} {f : X → Y} {g : X → Z}
    (h : Uniform A f g d) (y : Y) : (children A f g y).card ≤ d := by
  rcases (FinCount.slice A f y).eq_empty_or_nonempty with he|⟨u,hu⟩
  · simp [children,he]
  obtain ⟨hx,rfl⟩ := FinCount.mem.mp hu
  exact (h u hx).1

theorem lift_point (b : Bool) (u : Tri W) (hu : u ∈ support (retained S) q) :
    ∃ v ∈ S, v.q=q ∧ v.i=Rich.pt b u ∧ v.c=Rich.label u := by
  obtain ⟨e,he,rfl,rfl⟩ := read_support hu
  refine ⟨_,mem_raw.mp (mem_filter.mp he).1 b,rfl,?_,rfl⟩
  cases b <;> rfl

theorem groups (h : Levels S P d w) (q : Colour.Tuple W W) :
    Rich.Groups (support (retained S) q) P d := by
  constructor
  · intro b
    apply le_trans _ (h.people.upper q)
    apply card_le_card
    intro i hi
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hi
    obtain ⟨v,hv,he,hl,_⟩ := lift_point b u hu
    exact mem_image.mpr ⟨v,FinCount.mem.mpr ⟨hv,he⟩,hl⟩
  · intro b i
    apply le_trans _ (h.choices.upper (q,i))
    apply card_le_card_of_injOn Prod.snd
    · intro z hz
      obtain ⟨h₀,h₁⟩ := mem_filter.mp hz
      obtain ⟨u,hu,rfl⟩ := mem_image.mp h₀
      obtain ⟨v,hv,he,hl,hc⟩ := lift_point b u hu
      exact mem_image.mpr ⟨v,FinCount.mem.mpr ⟨hv,Prod.ext he (hl.trans h₁)⟩,hc⟩
    · exact fun _ hx _ hy he => Prod.ext ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm) he

theorem weight (h : Levels S P d w) (q : Colour.Tuple W W) (u : Tri W) :
    (FinCount.slice (High.panel (retained S) q) revTrip u).card ≤ w^2 := by
  let A (b : Bool) := FinCount.slice S atChoice ((q,Rich.pt b u),Rich.label u)
  have hm (b : Bool) : (A b).card ≤ w := by
    simpa only [children,image_id] using h.weight.upper ((q,Rich.pt b u),Rich.label u)
  apply le_trans _ (show (A false ×ˢ A true).card ≤ w^2 by
    rw [card_product,sq]
    exact Nat.mul_le_mul (hm _) (hm _))
  apply card_le_card_of_injOn (fun e => (part e false,part e true))
  · intro e he
    obtain ⟨he,ht⟩ := FinCount.mem.mp he
    obtain ⟨he,hp⟩ := FinCount.mem.mp he
    have hl (b : Bool) : part e b ∈ A b := by
      apply FinCount.mem.mpr
      refine ⟨mem_raw.mp (mem_filter.mp he).1 _,?_⟩
      rw [← ht,← hp]
      cases b <;> rfl
    exact mem_product.mpr ⟨hl _,hl _⟩
  · intro e _ f _ he
    exact (link_read e).symm.trans ((congrArg link he).trans (link_read f))

theorem survey [Fintype W] {D : Board W W} {g B : ℕ}
    {Γ : Finset (Square W)} {L : W → W → Finset (W × W)}
    (hc : Cyclic D Γ L B g) (ha : ∀ u ∈ S, Action L u)
    (h : Levels S P d w) (hh : (raw S).card ≤ 2*(retained S).card) :
    Survey D (retained S) (raw S) P d w :=
  ⟨filter_subset _ _,hh,groups h,weight h,baseline hc ha h⟩

end Turaudit.Steps
