module

public import Exact.Transfer

/-! Restrict the three-edge walks to a prescribed shore. Reversal is applied before the asymmetric crowded-edge test. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Exact
open SimpleGraph Finset Boards Pairing Low FinCount
open scoped Classical


set_option exponentiation.threshold 50000
def SplitAt {W : Type} (G : SimpleGraph W) (X : W → Prop) :=
  ∀ {x y}, G.Adj x y → (X x ↔ ¬ X y)

namespace Shore
variable {W : Type} [Fintype W] {G : SimpleGraph W} {D d q : ℕ}
    {s : UnitScale} {X : W → Prop}

def cutWalk (G : SimpleGraph W) (X : W → Prop) := (walks G).filter (fun z => X z.1)
def cutArm (G : SimpleGraph W) (q : ℕ) (X : W → Prop) := (arms G q).filter (fun z => X z.1)

theorem half (h : SplitAt G X) : (walks G).card ≤ 2*(cutWalk G X).card := by
  let rev := fun z : Walk W => (z.2.2.2,z.2.2.1,z.2.1,z.1)
  let A := cutWalk G X
  have ha : walks G ⊆ A ∪ A.image rev := by
    rintro ⟨v,u,w,t⟩ hh
    obtain ⟨h₁,h₂,h₃⟩ := walk_mem.mp hh
    by_cases hv : X v
    · exact mem_union_left _ (mem_filter.mpr ⟨hh,hv⟩)
    have hu := (h h₁.symm).mpr hv
    have hw := (h h₂).mp hu
    have ht := (h h₃.symm).mpr hw
    exact mem_union_right _ (mem_image.mpr ⟨(t,w,u,v),mem_filter.mpr
      ⟨walk_mem.mpr ⟨h₃.symm,h₂.symm,h₁.symm⟩,ht⟩,rfl⟩)
  exact (card_le_card ha).trans ((card_union_le _ _).trans
    ((Nat.add_le_add_left card_image_le _).trans_eq (two_mul _).symm))

theorem arm_count (hx : SplitAt G X) (hl : ∀ x, d ≤ G.degree x) (hd : ∀ x, G.degree x ≤ D) :
    2*G.edgeFinset.card*(d*d) ≤ 2*((cutArm G q X).card + 2*(paths G 2).card*D +
      (crowded G 2 q).card*(D*D)) := by
  have hs : cutWalk G X ⊆ cutArm G q X ∪ near G ∪ far G ∪ loaded G q := by
    intro r hr₀
    obtain ⟨hr,hx⟩ := mem_filter.mp hr₀
    by_cases h₁ : broad G 2 r.1 r.2.2.1
    · exact mem_union_left _ (mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hr,h₁⟩)))
    by_cases h₂ : broad G 2 r.2.1 r.2.2.2
    · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hr,h₂⟩))
    by_cases h₃ : (r.2.2.1,r.2.2.2) ∈ crowded G 2 q
    · exact mem_union_right _ (mem_filter.mpr ⟨hr,h₃⟩)
    exact mem_union_left _ (mem_union_left _ (mem_union_left _
      (mem_filter.mpr ⟨mem_filter.mpr ⟨hr,h₁,h₂,h₃⟩,hx⟩)))
  apply ((walk_count hl).trans (half hx)).trans
  apply Nat.mul_le_mul_left
  apply (card_le_card hs).trans
  have ha := (card_union_le (cutArm G q X) (near G))
  have hb := (card_union_le (cutArm G q X ∪ near G) (far G))
  have hc := (card_union_le (cutArm G q X ∪ near G ∪ far G) (loaded G q))
  linarith only [ha,hb,hc,near_le hd,far_le hd,loaded_le (q:=q) hd]

theorem arm_lower (hx : SplitAt G X) (h : Data s G q) : s.M 5 4999 ≤ (cutArm G q X).card := by
  have ha := arm_count (q:=q) hx h.lower h.upper
  have hh : s.M 5 5000 ≤ 2*G.edgeFinset.card*(s.M 1 1000*s.M 1 1000) := by
    refine le_trans ?_ (Nat.mul_le_mul_right _ h.total)
    rw [s.mul,s.mul]
  have hb : 2*(paths G 2).card*s.M 1 1006 ≤ s.M 5 4999 := by
    rw [mul_assoc]
    refine (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ h.mass)).trans ?_
    rw [s.mul]
    exact s.step _ (by decide) (by decide)
  have hc : (crowded G 2 q).card*(s.M 1 1006*s.M 1 1006) ≤ s.M 5 4999 := by
    refine (Nat.mul_le_mul_right _ h.load).trans ?_
    rw [s.mul,s.mul]
    exact s.mono _ (by decide)
  have ht : 6*s.M 5 4999 ≤ s.M 5 5000 := s.step _ (by decide) (by decide)
  omega

end Shore
end Turaudit.Exact
