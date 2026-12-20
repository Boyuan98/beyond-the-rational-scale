module

public import Audit.MatchHeavy

/-! Energy of common words on pairs. Compare the second moment with the stock, and split the charge among the light layer, the threshold relation and large hub fibres. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Matching
open Finset Pairing Transport
open scoped Classical
variable {P V W : Type*} {K : ℕ} {U : P → Finset (Spell W)} {E : Finset P}
    {x y z a b : P} {S : Finset W} {w u v t : Spell W} {H L R : ℝ}
variable {B : ℝ}

def triples (U : P → Finset (Spell W)) (E : Finset P) :=
  choices (E ×ˢ E) (fun e => common U e.1 e.2)

theorem triple_iff : ((x,y),w) ∈ triples U E ↔ (x ∈ E ∧ y ∈ E) ∧ w ∈ U x ∧ w ∈ U y := by
  rw [triples,mem_choices,mem_product,common_iff]

theorem Control.energy (h : Control U E H) :
    ((choices E U).card:ℝ)^2 ≤ H^4*((triples U E).card:ℝ) := by
  have hf : ∀ a∈choices E U, a.2∈E.biUnion U := by
    rintro ⟨x,w⟩ ha
    obtain ⟨hx,hw⟩ := mem_choices.mp ha
    exact mem_biUnion.mpr ⟨x,hx,hw⟩
  have he := FinCount.sharing (f:=Prod.snd) hf
  have hi : (FinCount.twins (choices E U) Prod.snd).card ≤ (triples U E).card := by
    apply card_le_card_of_injOn (fun e => ((e.1.1,e.2.1),e.1.2))
    · rintro ⟨⟨x,w⟩,y,t⟩ ha
      obtain ⟨⟨hx,hy⟩,ht⟩ := FinCount.twins_mem.mp ha
      obtain ⟨hx,hw⟩ := mem_choices.mp hx
      obtain ⟨hy,hv⟩ := mem_choices.mp hy
      exact triple_iff.mpr ⟨⟨hx,hy⟩,hw,(show w=t from ht) ▸ hv⟩
    · rintro ⟨⟨x,w⟩,y,t⟩ ha ⟨⟨x',w'⟩,y',t'⟩ hb hh
      have h₁ : w=t := (FinCount.twins_mem.mp ha).2
      have h₂ : w'=t' := (FinCount.twins_mem.mp hb).2
      simp only [Prod.mk.injEq] at hh
      rcases hh with ⟨⟨rfl,rfl⟩,rfl⟩
      rw [← h₁,← h₂]
  have hh := he.trans (Nat.mul_le_mul_left _ hi)
  apply le_trans _ (mul_le_mul_of_nonneg_right h.stock (Nat.cast_nonneg _))
  exact_mod_cast hh

def thin (U : P → Finset (Spell W)) (R : ℝ) (e : P × P) :=
  if ((common U e.1 e.2).card:ℝ) < R then common U e.1 e.2 else ∅

theorem thin_count (U : P → Finset (Spell W)) (hr : 0 ≤ R) (e : P × P) :
    ((thin U R e).card:ℝ) ≤ R := by
  unfold thin
  split
  · exact le_of_lt ‹_›
  · simpa using hr

def thick (U : P → Finset (Spell W)) (E : Finset P) (R : ℝ) :=
  choices (choices E (near U E R)) (fun e => common U e.1 e.2)

theorem thick_count (U : P → Finset (Spell W)) (E : Finset P) (R : ℝ) :
    (thick U E R).card ≤ (choices (choices E U) (partners U E R)).card := by
  apply card_le_card_of_injOn (fun e => ((e.1.1,e.2),e.1.2))
  · rintro ⟨⟨x,y⟩,w⟩ ha
    obtain ⟨he,hw⟩ := mem_choices.mp ha
    obtain ⟨hx,hy⟩ := mem_choices.mp he
    obtain ⟨h₁,h₂⟩ := common_iff.mp hw
    exact mem_choices.mpr ⟨mem_choices.mpr ⟨hx,h₁⟩,on_filter.mpr ⟨hy,h₂⟩⟩
  · rintro ⟨⟨x,y⟩,w⟩ _ ⟨⟨x',y'⟩,w'⟩ _ he
    simp only [Prod.mk.injEq] at he
    obtain ⟨⟨rfl,rfl⟩,rfl⟩ := he
    rfl

end Turaudit.Matching
