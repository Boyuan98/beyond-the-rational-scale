module

public import Audit.SmallDenseVary
public import Audit.SmallTrim

/-! The dense-intersection case with simultaneous pruning. Prescribing x incurs at most the total number of pairs sharing x' in the original support. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Small
open Finset SimpleGraph Pairing Filter PowScale Real Topology
open scoped Classical
variable {W E : Type*} {S T : Finset E} {p : E → Twin W} {q Q n m : ℕ}
    {A : Option Bool → W} {v : W} {b : Bool} {s : W × W} {ρ : ℝ}
variable {L : Finset (Single W)} {U : Finset (Twin W)} {D B R H K F g : ℕ} {k : Bool}
variable {V : Finset (Twin W)} {e f : Twin W}

theorem Links.many (h : Links L U) (sh : Shape L D)
    (hm : ∀ b, Many U (anchor b) H) : Many U pole (H^2) := by
  intro e he
  let A := FinCount.slice U pole (pole e)
  have ht : Many A (anchor true) H := by
    intro t ht
    apply (hm true t (FinCount.mem.mp ht).1).trans
    apply card_le_card
    intro u hu
    obtain ⟨hu,hx⟩ := FinCount.mem.mp hu
    exact FinCount.mem.mpr ⟨FinCount.mem.mpr ⟨hu,
      (congrArg Prod.fst hx).trans (FinCount.mem.mp ht).2⟩,hx⟩
  rw [sq]
  apply le_trans _ ht.size
  apply Nat.mul_le_mul_right
  apply (hm false e he).trans
  apply card_le_card_of_injOn (anchor true)
  · intro t ht
    obtain ⟨ht,hx⟩ := FinCount.mem.mp ht
    exact appears _ (FinCount.mem.mpr ⟨ht,congrArg Prod.fst hx⟩)
  · intro t ht s hs hx
    obtain ⟨ht,h₀⟩ := FinCount.mem.mp ht
    obtain ⟨hs,h₁⟩ := FinCount.mem.mp hs
    have hy := h₀.trans h₁.symm
    exact h.code (b:=false) sh ht hs (congrArg Prod.fst hy) (congrArg Prod.snd hy)
      (congrArg Prod.snd hx)

theorem Links.tests (h : Links L U) (sh : Shape L D) (hf : Few L Low.Step.z F)
    (hm : ∀ b, Many U (anchor b) H) (hh : 0<H) :
    Costs (doubles U) pick (L.card*F+(doubles U).card*D/H) := by
  have hi := fun t ht => (h.inside t ht).1
  have hv := fun b k => (h.vary sh (hm b) k).limits sh hi hh
  have hw := fun b => (h.vary sh (hm b) false).collisions sh hi hh
  refine ⟨⟨fun b => (h.centre sh hf b).relax (Nat.le_add_right _ _),
    fun b k => (hv b k).1.relax (Nat.le_add_left _ _),
    fun b k => (hv b k).2.relax (Nat.le_add_left _ _)⟩,?_,
    (hw false).1.trans (Nat.le_add_left _ _)⟩
  intro b
  have hb := (hw (!b)).2
  rw [Bool.not_not] at hb
  exact hb.trans (Nat.le_add_left _ _)

theorem dense [Fintype W] (h : Links L U) (sh : Shape L D) (hf : Few L Low.Step.z F)
    (ht : 2*((locations U (anchor false)).card+(locations U (anchor true)).card)*H ≤ U.card)
    (hc : Cap W m g) (hs : Shut L m) (hh : 0<H) (hd : 2*(g+3)*D ≤ H) :
    U.card*H^2 ≤ 4*(g+3)*(L.card*F) := by
  by_cases hp : 0<U.card
  · obtain ⟨V,hv,hu,h₀,h₁⟩ := trim ht hp
    have hm : ∀ b, Many V (anchor b) H := by rintro (_|_);exact h₀;exact h₁
    have h' := h.sub hv
    have hb := absorb (hc.total hs (fun t he => (h'.inside t he).1) (h'.tests sh hf hm hh)) hh hd
    have hw := twins_down (h'.many sh hm)
    have he := Nat.mul_le_mul_right (H^2) hu
    unfold doubles at hb
    linarith only [he,hw,hb]
  · rw [Nat.eq_zero_of_not_pos hp,zero_mul]; exact Nat.zero_le _

end Turaudit.Small
