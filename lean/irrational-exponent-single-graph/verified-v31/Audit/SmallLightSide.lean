module

public import Audit.SmallLightCode

/-! Two distinct encodings for a prescribed witness are retained. At equal exponents the bound with a prescribed state is essential. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Small
open Finset SimpleGraph Pairing Filter PowScale Real Topology
open scoped Classical
variable {W E : Type*} {S T : Finset E} {p : E → Twin W} {q Q n m : ℕ}
    {A : Option Bool → W} {v : W} {b : Bool} {s : W × W} {ρ : ℝ}
variable {L : Finset (Single W)} {U : Finset (Twin W)} {D B R H K F g : ℕ} {k : Bool}
variable {P : Finset (Single W)} {X Y : ℕ}

def shared (L : Finset (Single W)) := FinCount.twins L Low.Step.z

def debitAt (X B Y F D : ℕ) := X^2*(B*B) + Y*F + min (Y*F*D) (X^2*(D^2*B))

structure Side (L : Finset (Single W)) (b : Bool) (q : ℕ) : Prop where
  centre : Limit (shared L) (atSide id b) (atZ id) q
  next : ∀ k, Limit (shared L) (atSide id b) (other id b k) q
  repeatRow : (collide (shared L) id (row (!b))).card ≤ q
  wit : ∀ k, Limit (shared L) (atSide id b) (witness id k) q

theorem by_state {f : Twin W → W} {g : W × W → W} (b k : Bool) :
    Given (success (shared L) (atSide id b) f g) (strip b k) f := by
  intro e he t ht hx
  obtain ⟨he,h₁⟩ := mem_filter.mp he
  obtain ⟨ht,h₂⟩ := mem_filter.mp ht
  exact h₁.trans ((congrArg g ((strip_vary _ b k).state _ he _ ht hx)).trans h₂.symm)

theorem light_side (sh : Shape L D) (hf : Few L Low.Step.z F)
    (hx : (locations L (row b)).card ≤ X) (hb : Few L (joint b) B)
    (hy : (locations L (joint b)).card ≤ Y) : Side L b (debitAt X B Y F D) := by
  have hs : ∀ e ∈ shared L, atSide id b e ∈ states L b := fun _ he => in_states b he
  have hi : shared L ⊆ FinCount.twins L Low.Step.z := Subset.refl _
  have he := state_count hx
  have h₁ := (central hi hs hb).relax (Nat.mul_le_mul_right (B*B) he)
  have h₂ := Nat.mul_le_mul_right F hy
  have h₃ : (locations L (joint b)).card*F ≤ debitAt X B Y F D := by unfold debitAt;omega
  refine ⟨h₁.relax (by unfold debitAt;omega),?_,?_,?_⟩
  · intro k g
    exact (prescribed_next (b:=b) (k:=k) sh (filter_subset _ _) hf
      (by_state b k)).trans h₃
  · apply le_trans _ h₃
    apply prescribed_next (k:=false) sh (filter_subset _ _) hf
    intro e ht u hu hg
    obtain ⟨_,ht⟩ := mem_filter.mp ht
    obtain ⟨_,hu⟩ := mem_filter.mp hu
    have hh := congrArg Prod.snd hg
    exact ht.trans ((congrArg (row (!b)) hh).trans hu.symm)
  · intro k g
    apply le_trans _ (Nat.le_add_left _ _)
    apply le_min
    · exact (prescribed_wit (b:=b) (k:=k) sh (filter_subset _ _) hf
        (by_state b k)).trans (Nat.mul_le_mul_right _ h₂)
    · exact (guess_witness sh hi hs hb k g).trans (Nat.mul_le_mul_right _ he)

theorem repeat_wit (sh : Shape L D) :
    (collide (shared L) id Low.Step.w).card ≤ L.card*D^2 := by
  apply FinCount.upper (f:=Prod.fst)
  · intro e he
    exact (FinCount.twins_mem.mp (mem_filter.mp he).1).1.1
  intro t _
  apply le_trans _ (sh.by_wit t.w none t.z)
  apply card_le_card_of_injOn Prod.snd
  · intro e he
    obtain ⟨he,ht⟩ := FinCount.mem.mp he
    obtain ⟨he,hw⟩ := mem_filter.mp he
    obtain ⟨⟨_,hu⟩,hz⟩ := FinCount.twins_mem.mp he
    exact mem_filter.mpr ⟨hu,hw.symm.trans (congrArg Low.Step.w ht),
      hz.symm.trans (congrArg Low.Step.z ht)⟩
  · intro e he f hf hx
    exact Prod.ext ((FinCount.mem.mp he).2.trans (FinCount.mem.mp hf).2.symm) hx

end Turaudit.Small
