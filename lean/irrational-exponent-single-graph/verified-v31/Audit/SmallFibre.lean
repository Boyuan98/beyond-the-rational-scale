module

public import Audit.SmallGather

/-! After fixing the state and one full step, the other step lies in a single prescribed coordinate pair fibre. -/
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

def coord (k : Bool) (s : W × W) := if k then s.2 else s.1

theorem with_row (b k : Bool) (e : Twin W) :
    (arm id k e).r b = coord k (atSide id b e) := by cases k <;> rfl

theorem arm_eq (k : Bool) (hh : arm id k e=arm id k f)
    (ht : arm id (!k) e=arm id (!k) f) : e=f := by
  cases k
  · exact Prod.ext hh ht
  · exact Prod.ext ht hh

theorem arm_z (k : Bool) (he : e ∈ FinCount.twins L Low.Step.z) : (arm id k e).z=e.1.z := by
  cases k
  · rfl
  · exact (FinCount.twins_mem.mp he).2.symm

theorem conditional (hi : U ⊆ FinCount.twins L Low.Step.z)
    (hp : ∀ e ∈ U, atSide id b e ∈ P) (hf : Few L (joint b) B)
    (hc : ∀ s, ∃ A : Finset (Single W), A.card ≤ K ∧
      ∀ e ∈ U, atSide id b e=s → arm id k e ∈ A) :
    U.card ≤ P.card*(K*B) := by
  apply FinCount.upper hp
  intro s _
  obtain ⟨A,ha,ht⟩ := hc s
  apply le_trans _ (Nat.mul_le_mul_right B ha)
  apply FinCount.upper (f:=arm id k)
  · intro e he
    exact ht e (FinCount.mem.mp he).1 (FinCount.mem.mp he).2
  intro t _
  apply le_trans _ (hf (t.z,coord (!k) s))
  apply card_le_card_of_injOn (arm id (!k))
  · intro e he
    obtain ⟨he,hx⟩ := FinCount.mem.mp he
    obtain ⟨he,hs⟩ := FinCount.mem.mp he
    have hz := arm_z k (hi he)
    rw [hx] at hz
    exact FinCount.mem.mpr ⟨arms (p:=id) (hi he) _,Prod.ext ((arm_z (!k) (hi he)).trans hz.symm)
      ((with_row _ _ e).trans (congrArg (coord (!k)) hs))⟩
  · intro e he f hf hx
    exact arm_eq k ((FinCount.mem.mp he).2.trans (FinCount.mem.mp hf).2.symm) hx

theorem central (hi : U ⊆ FinCount.twins L Low.Step.z)
    (hp : ∀ e ∈ U, atSide id b e ∈ P) (hf : Few L (joint b) B) :
    Limit U (atSide id b) (atZ id) (P.card*(B*B)) := by
  intro g
  apply conditional (k:=false) ((filter_subset _ _).trans hi)
    (fun e he => hp _ (mem_filter.mp he).1) hf
  intro s
  refine ⟨_,hf (g s,s.1),?_⟩
  intro e he hs
  obtain ⟨hu,hg⟩ := mem_filter.mp he
  rw [hs] at hg
  exact FinCount.mem.mpr ⟨(FinCount.twins_mem.mp (hi hu)).1.1,
    Prod.ext hg (congrArg (fun t : W × W => t.1) hs)⟩

end Turaudit.Small
