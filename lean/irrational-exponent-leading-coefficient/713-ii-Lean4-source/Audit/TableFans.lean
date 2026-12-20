module

public import Audit.TableCore

/-! Apply the third moment to all endpoint pairs. The ordered triples still include repeats; one charge for broad pairs will remove those repeats. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Boards
open SimpleGraph Finset Pairing Low FinCount
open scoped Classical
variable {W : Type*} [Fintype W] {G : SimpleGraph W} {D d q : ℕ}

abbrev Fan (W : Type*) := (W × W) × (Fin 3 → W × W)

def fibre (G : SimpleGraph W) (q : ℕ) (p : W × W) :=
  (univ : Finset (W × W)).filter fun e => Arm G q p.1 p.2 e.1 e.2

def fans (G : SimpleGraph W) (q : ℕ) := choices (univ : Finset (W × W)) fun p =>
  Fintype.piFinset fun _ : Fin 3 => fibre G q p

theorem fan_mem {r : Fan W} :
    r ∈ fans G q ↔ ∀ i, Arm G q r.1.1 r.1.2 (r.2 i).1 (r.2 i).2 := by
  rcases r with ⟨p,f⟩
  simp only [fans,mem_choices,mem_univ,true_and,Fintype.mem_piFinset,fibre,mem_filter]

theorem fan_count :
    (arms G q).card^3 ≤ (Fintype.card W)^4*(fans G q).card := by
  have ht : (arms G q).card ≤ (choices univ (fibre G q)).card := by
    apply card_le_card_of_injOn (fun r => ((r.1,r.2.2.2),r.2.1,r.2.2.1))
    · rintro ⟨v,A,a,j⟩ h
      exact mem_choices.mpr ⟨mem_univ _,mem_filter.mpr ⟨mem_univ _,arm_mem.mp h⟩⟩
    · rintro ⟨v,A,a,j⟩ _ ⟨v',A',a',j'⟩ _ h
      simp only [Prod.mk.injEq] at h ⊢
      tauto
  have ha : (∑ p, (fibre G q p).card)^3 ≤
      (univ : Finset (W × W)).card^2 * ∑ p, (fibre G q p).card^3 := by
    exact_mod_cast Count.moment13 univ (fun p => ((fibre G q p).card:ℝ)) (by intros; positivity)
  rw [card_choices] at ht
  rw [card_univ,Fintype.card_prod,← sq,← pow_mul] at ha
  rw [fans,card_choices]
  simp only [Fintype.card_piFinset_const]
  exact (Nat.pow_le_pow_left ht _).trans ha

end Turaudit.Boards
