module

public import Exact.CutArms

/-! Third moment and removal of bad fans on the chosen shore. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Exact
open SimpleGraph Finset Boards Pairing Low FinCount
open scoped Classical


set_option exponentiation.threshold 50000
namespace Shore
variable {W : Type} [Fintype W] {G : SimpleGraph W} {D d q : ℕ}
    {s : UnitScale} {X : W → Prop}

def pairs (X : W → Prop) := (univ : Finset (W × W)).filter fun p => X p.1
def cutFans (G : SimpleGraph W) (q : ℕ) (X : W → Prop) :=
  choices (pairs X) fun p => Fintype.piFinset fun _ : Fin 3 => fibre G q p
def cutNeat (G : SimpleGraph W) (q : ℕ) (X : W → Prop) :=
  (neat G q).filter fun r => X r.1.1

theorem cut_fan_mem {r : Fan W} : r∈cutFans G q X ↔ r∈fans G q ∧ X r.1.1 := by
  rcases r with ⟨p,f⟩
  simp only [cutFans,fans,pairs,mem_choices,mem_filter,mem_univ,true_and,and_comm]

theorem fan_count (G : SimpleGraph W) (q : ℕ) (X : W → Prop) :
    (cutArm G q X).card^3 ≤ (Fintype.card W)^4*(cutFans G q X).card := by
  have ht : (cutArm G q X).card ≤ (choices (pairs X) (fibre G q)).card := by
    apply card_le_card_of_injOn (fun r => ((r.1,r.2.2.2),r.2.1,r.2.2.1))
    · rintro ⟨v,A,a,j⟩ h
      obtain ⟨ha,hx⟩ := mem_filter.mp h
      exact mem_choices.mpr ⟨mem_filter.mpr ⟨mem_univ _,hx⟩,mem_filter.mpr
        ⟨mem_univ _,arm_mem.mp ha⟩⟩
    · rintro ⟨v,A,a,j⟩ _ ⟨v',A',a',j'⟩ _ h
      simp only [Prod.mk.injEq] at h ⊢
      tauto
  have ha : (∑ p∈pairs X, (fibre G q p).card)^3 ≤
      (pairs X).card^2 * ∑ p∈pairs X, (fibre G q p).card^3 := by
    exact_mod_cast Count.moment13 (pairs X) (fun p => ((fibre G q p).card:ℝ))
      (by intros; positivity)
  rw [card_choices] at ht
  rw [cutFans,card_choices]
  simp only [Fintype.card_piFinset_const]
  apply ((Nat.pow_le_pow_left ht _).trans ha).trans
  have he := Nat.pow_le_pow_left (card_le_univ (pairs X)) 2
  rw [Fintype.card_prod,←sq,←pow_mul] at he
  exact Nat.mul_le_mul_right _ he

theorem neat_count (X : W → Prop) (hd : ∀ x, G.degree x ≤ D) :
    (cutFans G q X).card ≤ (cutNeat G q X).card + 9*((paths G 2).card*(Fintype.card W*D)) := by
  let S := (univ : Finset (Fin 3 × Fin 3))
  let F := fun r : Fin 3 × Fin 3 => flagged G q r.1 r.2
  have hs : cutFans G q X ⊆ cutNeat G q X ∪ S.biUnion F := by
    intro r hr₀
    obtain ⟨hr,hx⟩ := cut_fan_mem.mp hr₀
    by_cases h : ∀ i j, i≠j → light G (r.2 i).2 (r.2 j).2
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_filter.mpr ⟨hr,h⟩,hx⟩)
    push Not at h
    obtain ⟨i,j,he,hh⟩ := h
    exact mem_union_right _ (mem_biUnion.mpr ⟨(i,j),mem_univ _,
      mem_filter.mpr ⟨hr,he,of_not_not hh⟩⟩)
  apply (card_le_card hs).trans
  apply (card_union_le _ _).trans
  apply Nat.add_le_add_left
  apply card_biUnion_le.trans
  have hS : S.card=9 := by simp [S]
  rw [← hS]
  exact sum_le_card_nsmul S _ _ (fun r _ => flag_bound hd r.1 r.2)

theorem fan_lower (hx : SplitAt G X) (h : Data s G q) : s.M 7 6949 ≤ (cutFans G q X).card := by
  apply s.cancel 8 8048
  calc
    _ = (s.M 5 4999)^3 := by rw [s.mul,s.pow]
    _ ≤ (cutArm G q X).card^3 := Nat.pow_le_pow_left (arm_lower hx h) _
    _ ≤ _ := fan_count G q X
    _ ≤ _ := Nat.mul_le_mul_right _ ((Nat.pow_le_pow_left h.vertices 4).trans
      (by rw [s.pow]))

theorem neat_lower (hx : SplitAt G X) (h : Data s G q) : s.M 7 6948 ≤ (cutNeat G q X).card := by
  have he : 9*((paths G 2).card*(Fintype.card W*s.M 1 1006)) ≤ s.M 7 6948 := by
    refine (Nat.mul_le_mul_left _ (Nat.mul_le_mul h.mass (Nat.mul_le_mul_right _ h.vertices))).trans ?_
    rw [s.mul,s.mul]
    exact s.step _ (by decide) (by decide)
  have ha := (fan_lower hx h).trans (neat_count X h.upper)
  have hb : 2*s.M 7 6948 ≤ s.M 7 6949 := s.step _ (by decide) (by decide)
  omega

end Shore
end Turaudit.Exact
