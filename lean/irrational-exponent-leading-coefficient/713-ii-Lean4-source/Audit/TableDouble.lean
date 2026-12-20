module

public import Audit.TableMarks

/-! The diagonal and all heavy pairs of witnessing lines have one common cost. The remaining meeting point is unique. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Boards
open SimpleGraph Finset Pairing Low FinCount
open scoped Classical
variable {W : Type*} [Fintype W] {G : SimpleGraph W} {D d q : ℕ}
variable {P : Pencil G q} {j l z : W} {i t : Fin 3}

def Pencil.meetings (P : Pencil G q) :=
  (univ : Finset ((W × W) × W)).filter fun e =>
    e.1.1 ∈ P.J ∧ e.1.2 ∈ P.J ∧ e.2 ∈ P.marked e.1.1 ∧ e.2 ∈ P.marked e.1.2 ∧
      light G e.1.1 e.1.2

theorem Pencil.meets :
    ((j,l),z) ∈ P.meetings ↔
      j ∈ P.J ∧ l ∈ P.J ∧ z ∈ P.marked j ∧ z ∈ P.marked l ∧ light G j l := by
  rw [Pencil.meetings,mem_filter]
  exact and_iff_right (mem_univ _)

theorem Pencil.meet_count (P : Pencil G q) :
    P.pairs.card^2 ≤ Fintype.card W*(P.meetings.card+(paths G 2).card) := by
  have hh := sharing (S:=P.pairs) (f:=Prod.snd) (T:=univ) (fun _ _ => mem_univ _)
  rw [card_univ] at hh
  apply hh.trans
  apply Nat.mul_le_mul_left
  refine le_trans ?_ (card_union_le P.meetings (paths G 2))
  apply card_le_card_of_injOn (fun e => ((e.1.1,e.2.1),e.1.2))
  · rintro ⟨⟨a,x⟩,⟨b,y⟩⟩ h
    obtain ⟨⟨ha,hb⟩,he⟩ := twins_mem.mp h
    change x=y at he
    subst y
    obtain ⟨ha,hx⟩ := mem_choices.mp ha
    obtain ⟨hb,hy⟩ := mem_choices.mp hb
    by_cases ht : light G a b
    · exact mem_union_left _ (P.meets.mpr ⟨ha,hb,hx,hy,ht⟩)
    exact mem_union_right _ ((path_mem G 2).mpr
      ⟨of_not_not ht,(P.mark_mem.mp hx).1.symm,(P.mark_mem.mp hy).1.symm⟩)
  · rintro ⟨⟨a,x⟩,⟨b,y⟩⟩ h ⟨⟨a',x'⟩,⟨b',y'⟩⟩ h' he
    obtain ⟨_,h₁⟩ := twins_mem.mp h
    obtain ⟨_,h₂⟩ := twins_mem.mp h'
    change x=y at h₁
    change x'=y' at h₂
    subst y y'
    simp only [Prod.mk.injEq] at he ⊢
    tauto

end Turaudit.Boards
