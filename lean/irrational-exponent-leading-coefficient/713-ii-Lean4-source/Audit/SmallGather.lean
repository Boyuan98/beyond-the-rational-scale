module

public import Audit.SmallDense

/-! For a thin intersection, use its shared endpoint only to choose a pair of fibres. Both steps are then drawn independently from the full fibres. -/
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

abbrev Root (W : Type*) := (W × W) × W
def key (e : Twin W) : Root W := ((e.1.r false,e.2.r false),e.1.z)
def gather (L : Finset (Single W)) (C : Finset (Root W)) :=
  (FinCount.twins L Low.Step.z).filter fun e => key e ∈ C

def fibre (L : Finset (Single W)) (z x : W) := FinCount.slice L (joint false) (z,x)

structure Active (L : Finset (Single W)) (C : Finset (Root W)) (K : ℕ) : Prop where
  distinct : ∀ t ∈ C, t.1.1≠t.1.2
  left : ∀ t ∈ C, K ≤ (fibre L t.2 t.1.1).card
  right : ∀ t ∈ C, K ≤ (fibre L t.2 t.1.2).card

theorem gather_mem : e ∈ gather L C ↔ (e.1 ∈ L ∧ e.2 ∈ L) ∧ e.1.z=e.2.z ∧ key e ∈ C := by
  rw [gather,mem_filter,FinCount.twins_mem]
  tauto

theorem gather_pairs (e : Twin W) (he : e ∈ gather L C) :
    id e ∈ FinCount.twins L Low.Step.z := (mem_filter.mp he).1

theorem fibre_mem {z x : W} {u : Single W} :
    u ∈ fibre L z x ↔ u ∈ L ∧ u.z=z ∧ u.r false=x := by
  rw [fibre,FinCount.mem,joint,Prod.mk.injEq]

theorem slice_gather {t : Root W} (h : t ∈ C) :
    FinCount.slice (gather L C) key t = fibre L t.2 t.1.1 ×ˢ fibre L t.2 t.1.2 := by
  ext e
  rw [FinCount.mem,gather_mem,mem_product,fibre_mem,fibre_mem]
  constructor
  · rintro ⟨⟨⟨hl,hr⟩,he,_⟩,rfl⟩
    exact ⟨⟨hl,rfl,rfl⟩,hr,he.symm,rfl⟩
  · rcases t with ⟨⟨x,y⟩,z⟩
    rintro ⟨⟨hl,h₀,h₁⟩,hr,h₂,h₃⟩
    have ht : key e=((x,y),z) := Prod.ext (Prod.ext h₁ h₃) h₀
    exact ⟨⟨⟨hl,hr⟩,h₀.trans h₂.symm,ht.symm ▸ h⟩,ht⟩

theorem Active.lower (h : Active L C K) : C.card*K^2 ≤ (gather L C).card := by
  have ht : ∀ e ∈ gather L C, key e ∈ C := fun _ he => (gather_mem.mp he).2.2
  rw [FinCount.split ht,← smul_eq_mul,← sum_const]
  apply sum_le_sum
  intro t ht
  rw [slice_gather ht,card_product,sq]
  exact Nat.mul_le_mul (h.left _ ht) (h.right _ ht)

end Turaudit.Small
