module

public import Audit.SmallFibre

/-! Prescribing a witness or a next coordinate at one state in the original fixed-base pairing. -/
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
variable {C : Finset ((W × W) × W)} {P : Finset (W × W)} {Y : ℕ}

theorem guess_witness (sh : Shape L D) (hi : U ⊆ FinCount.twins L Low.Step.z)
    (hp : ∀ e ∈ U, atSide id b e ∈ P) (hf : Few L (joint b) B) (k : Bool) :
    Limit U (atSide id b) (witness id k) (P.card*(D^2*B)) := by
  intro g
  apply conditional (k:=k) ((filter_subset _ _).trans hi)
    (fun _ he => hp _ (mem_filter.mp he).1) hf
  intro s
  refine ⟨_,sh.by_wit (g s) (some b) (coord k s),?_⟩
  intro e he hs
  obtain ⟨hu,hg⟩ := mem_filter.mp he
  rw [hs] at hg
  exact mem_filter.mpr ⟨arms (p:=id) (hi hu) k,hg,(with_row b k e).trans
    (congrArg (coord k) hs)⟩

theorem guess_next (hi : U ⊆ FinCount.twins L Low.Step.z)
    (hp : ∀ e ∈ U, atSide id true e ∈ P) (hf : Few L (joint true) B)
    (ha : Few L across K) (k : Bool) :
    Limit U (atSide id true) (other id true k) (P.card*(K*B)) := by
  intro g
  apply conditional (k:=k) ((filter_subset _ _).trans hi)
    (fun _ he => hp _ (mem_filter.mp he).1) hf
  intro s
  refine ⟨_,ha (g s,coord k s),?_⟩
  intro e he hs
  obtain ⟨hu,hg⟩ := mem_filter.mp he
  rw [hs] at hg
  exact FinCount.mem.mpr ⟨arms (p:=id) (hi hu) k,
    Prod.ext hg ((with_row true k e).trans (congrArg (coord k) hs))⟩

def states (L : Finset (Single W)) (b : Bool) :=
  locations L (row b) ×ˢ locations L (row b)

theorem in_states (b : Bool) (he : e ∈ FinCount.twins L Low.Step.z) :
    atSide id b e ∈ states L b :=
  mem_product.mpr ⟨appears _ (FinCount.twins_mem.mp he).1.1,appears _ (FinCount.twins_mem.mp he).1.2⟩

theorem state_count (h : (locations L (row b)).card ≤ R) : (states L b).card ≤ R^2 := by
  rw [states,card_product,← sq]
  exact Nat.pow_le_pow_left h _

theorem side_cost (sh : Shape L D) (hi : U ⊆ FinCount.twins L Low.Step.z)
    (hp : (locations L (row true)).card ≤ R) (hf : Few L (joint true) B)
    (ha : Few L across K) :
    let q := R^2*((B+D^2+K)*B)
    Limit U (atSide id true) (atZ id) q ∧
    (∀ k, Limit U (atSide id true) (witness id k) q) ∧
    ∀ k, Limit U (atSide id true) (other id true k) q := by
  have hu : ∀ e ∈ U, atSide id true e ∈ states L true := fun _ he => in_states true (hi he)
  have hh := state_count hp
  exact ⟨(central hi hu hf).relax (Nat.mul_le_mul hh (Nat.mul_le_mul_right _ (by omega))),
    fun k => (guess_witness sh hi hu hf k).relax
      (Nat.mul_le_mul hh (Nat.mul_le_mul_right _ (by omega))),
    fun k => (guess_next hi hu hf ha k).relax
      (Nat.mul_le_mul hh (Nat.mul_le_mul_right _ (by omega)))⟩

end Turaudit.Small
