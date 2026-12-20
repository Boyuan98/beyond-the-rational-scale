module

public import Audit.RichBase

/-! A finite cover in blocks of at most M elements, with one partial block allowed per fibre. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Rich
open Finset SimpleGraph Cubic
open scoped Classical
variable {W Z : Type*} {M : ℕ}

def index (A : Finset W) (x : W) := if h : x ∈ A then (Fintype.equivFin ↥A ⟨x,h⟩).val else 0
def bin (A : Finset W) (M : ℕ) (x : W) := index A x / M
def part (A : Finset W) (M i : ℕ) := FinCount.slice A (bin A M) i
def labels (A : Finset W) (M : ℕ) := range (A.card/M+1)

theorem idx_lt {A : Finset W} {x : W} (hx : x ∈ A) : index A x < A.card := by
  rw [index,dite_eq_left hx]
  exact ((Fintype.equivFin ↥A ⟨x,hx⟩).isLt).trans_eq (Fintype.card_coe _)

theorem idx_inj (A : Finset W) : Set.InjOn (index A) A := by
  intro x hx y hy he
  change x ∈ A at hx
  change y ∈ A at hy
  rw [index,dite_eq_left hx,index,dite_eq_left hy] at he
  exact congrArg Subtype.val ((Fintype.equivFin ↥A).injective (Fin.ext he))

theorem part_size (hm : 0<M) (A : Finset W) (i : ℕ) : (part A M i).card ≤ M := by
  apply le_trans _ (card_range M).le
  apply card_le_card_of_injOn (fun x => index A x % M)
  · exact fun _ _ => mem_range.mpr (Nat.mod_lt _ hm)
  · intro x hx y hy he
    obtain ⟨hx,h₁⟩ := FinCount.mem.mp hx
    obtain ⟨hy,h₂⟩ := FinCount.mem.mp hy
    apply idx_inj A hx hy
    unfold bin at h₁ h₂
    change index A x % M = index A y % M at he
    have h := Nat.mod_add_div (index A x) M
    rw [he,h₁,← h₂,Nat.mod_add_div] at h
    exact h.symm

theorem part_label (M : ℕ) {A : Finset W} {x : W} (hx : x ∈ A) :
    bin A M x ∈ labels A M :=
  mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (idx_lt hx).le))

theorem label_size (M : ℕ) (A : Finset W) : (labels A M).card*M ≤ A.card+M := by
  rw [labels,card_range,add_mul,one_mul]
  exact Nat.add_le_add_right (Nat.div_mul_le_self _ _) _

def chunks (D : Finset Z) (S : Z → Finset W) (M : ℕ) :=
  Pairing.choices D (fun z => labels (S z) M)

theorem chunks_size (D : Finset Z) (S : Z → Finset W) (M : ℕ) :
    (chunks D S M).card*M ≤ (∑ z ∈ D,(S z).card)+D.card*M := by
  rw [chunks,Pairing.card_choices,sum_mul]
  apply le_trans (sum_le_sum (s:=D) (fun z _ => label_size M (S z)))
  rw [sum_add_distrib,sum_const,smul_eq_mul]

end Turaudit.Rich
