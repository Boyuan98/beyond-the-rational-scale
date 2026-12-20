module

public import Audit.TableWalk

/-! Charge inadmissible walks to the ordered two-paths, including the diagonal. Control all endpoints without a further deletion for incident endpoints. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Boards
open SimpleGraph Finset Pairing Low FinCount
open scoped Classical
variable {W : Type*} [Fintype W] {G : SimpleGraph W} {D d q : ℕ}

def near (G : SimpleGraph W) := (walks G).filter fun r => broad G 2 r.1 r.2.2.1
def far (G : SimpleGraph W) := (walks G).filter fun r => broad G 2 r.2.1 r.2.2.2
def loaded (G : SimpleGraph W) (q : ℕ) :=
  (walks G).filter fun r => (r.2.2.1,r.2.2.2) ∈ crowded G 2 q

theorem near_le (hd : ∀ x, G.degree x ≤ D) :
    (near G).card ≤ (paths G 2).card*D := by
  let T : (W × W) × W → Finset W := fun z => G.neighborFinset z.1.2
  refine le_trans ?_ (choices_le (S:=paths G 2) (T:=T) fun z _ =>
    (G.card_neighborFinset_eq_degree _).le.trans (hd _))
  apply card_le_card_of_injOn (fun r => (((r.1,r.2.2.1),r.2.1),r.2.2.2))
  · rintro ⟨v,A,a,j⟩ h
    obtain ⟨ht,he⟩ := mem_filter.mp h
    obtain ⟨h₁,h₂,h₃⟩ := walk_mem.mp ht
    exact mem_choices.mpr ⟨(path_mem G 2).mpr ⟨he,h₁,h₂.symm⟩,
      (G.mem_neighborFinset _ _).mpr h₃⟩
  · rintro ⟨v,A,a,j⟩ _ ⟨v',A',a',j'⟩ _ h
    simp only [Prod.mk.injEq] at h ⊢
    tauto

theorem far_le (hd : ∀ x, G.degree x ≤ D) :
    (far G).card ≤ (paths G 2).card*D := by
  apply le_trans _ (near_le hd)
  apply card_le_card_of_injOn (fun r => (r.2.2.2,r.2.2.1,r.2.1,r.1))
  · rintro ⟨v,A,a,j⟩ h
    obtain ⟨ht,he⟩ := mem_filter.mp h
    obtain ⟨h₁,h₂,h₃⟩ := walk_mem.mp ht
    refine mem_filter.mpr ⟨walk_mem.mpr ⟨h₃.symm,h₂.symm,h₁.symm⟩,?_⟩
    exact of_not_not fun hh => (show light G j A from hh).symm he
  · rintro ⟨v,A,a,j⟩ _ ⟨v',A',a',j'⟩ _ h
    simp only [Prod.mk.injEq] at h ⊢
    tauto

theorem loaded_le (hd : ∀ x, G.degree x ≤ D) :
    (loaded G q).card ≤ (crowded G 2 q).card*(D*D) := by
  let T : W × W → Finset (W × W) := fun z =>
    choices (G.neighborFinset z.1) fun A => G.neighborFinset A
  have hh : ∀ z, (T z).card ≤ D*D := fun _ =>
    (choices_le fun A _ => (G.card_neighborFinset_eq_degree A).le.trans (hd _)).trans
      (Nat.mul_le_mul_right _ ((G.card_neighborFinset_eq_degree _).le.trans (hd _)))
  apply le_trans _ (choices_le (S:=crowded G 2 q) (T:=T) fun z _ => hh z)
  apply card_le_card_of_injOn (fun r => ((r.2.2.1,r.2.2.2),r.2.1,r.1))
  · rintro ⟨v,A,a,j⟩ h
    obtain ⟨ht,he⟩ := mem_filter.mp h
    obtain ⟨h₁,h₂,h₃⟩ := walk_mem.mp ht
    exact mem_choices.mpr ⟨he,mem_choices.mpr ⟨(G.mem_neighborFinset _ _).mpr h₂.symm,
      (G.mem_neighborFinset _ _).mpr h₁.symm⟩⟩
  · rintro ⟨v,A,a,j⟩ _ ⟨v',A',a',j'⟩ _ h
    simp only [Prod.mk.injEq] at h ⊢
    tauto

end Turaudit.Boards
