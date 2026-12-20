module

public import Audit.SmallTwins

/-! One debit per state for the largest central, witness and next-coordinate fibres. Summing before the walk permits very unbalanced state degrees. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Small
open Finset SimpleGraph Pairing Filter PowScale Real Topology
open scoped Classical
variable {W E : Type*} {S T : Finset E} {p : E → Twin W} {q Q n m : ℕ}
    {A : Option Bool → W} {v : W} {b : Bool} {s : W × W} {ρ : ℝ}
def locations {U : Type*} (S : Finset E) (x : E → U) := S.image x

theorem total_one {U L M : Type*} (D : Darts.Table U E L M)
    (h : ∀ e, D.w e=1) (S : Finset E) (b : Bool) (u : U) :
    Darts.total D S b u = Peel.degree (D.loc b) (fun _ => 1) S u := by
  simp only [Darts.total,Darts.billAt,Peel.degree,and_true,h]

variable [Fintype W]

def amount (S : Finset E) (p : E → Twin W) (b : Bool) (s : W × W) :=
  most S (atSide p b) (atZ p) s +
  (most S (atSide p b) (witness p false) s + most S (atSide p b) (witness p true) s) +
  (most S (atSide p b) (other p b false) s + most S (atSide p b) (other p b true) s)

theorem fees [Nonempty W] (h : Tests S p q) (b : Bool) :
    ∑ s ∈ locations S (atSide p b), amount S p b s ≤ 5*q := by
  unfold amount
  simp only [sum_add_distrib]
  have h₀ := (h.centre b).sum
  have h₁ := (h.wit b false).sum
  have h₂ := (h.wit b true).sum
  have h₃ := (h.next b false).sum
  have h₄ := (h.next b true).sum
  apply (Nat.add_le_add (Nat.add_le_add h₀ (Nat.add_le_add h₁ h₂)) (Nat.add_le_add h₃ h₄)).trans
  omega

def due (S : Finset E) (p : E → Twin W) (ρ : ℝ) (b : Bool) (s : W × W) : ℝ :=
  amount S p b s / ρ

theorem debit [Nonempty W] (h : Tests S p q) (hr : 0 < ρ) (b : Bool) :
    Peel.fees (atSide p b) (due S p ρ b) S ≤ 5*q/ρ := by
  unfold Peel.fees due
  rw [← sum_div,← Nat.cast_sum]
  exact div_le_div_of_nonneg_right (by have hh := fees h b; unfold locations at hh; exact_mod_cast hh) hr.le

theorem select [Nonempty W] (h : Tests S p q) (hr : 0 < ρ)
    (hg : 10*q < ρ*S.card) :
    ∃ T ⊆ S, T.Nonempty ∧ ∀ b, ∀ s ∈ locations T (atSide p b),
      (amount S p b s:ℝ) ≤ ρ*Darts.total (network p) T b s := by
  have h₀ : ∀ b, ∀ s, 0 ≤ due S p ρ b s :=
    fun _ _ => div_nonneg (Nat.cast_nonneg _) hr.le
  have ht := (add_le_add (debit h hr false) (debit h hr true)).trans_lt
    (show 5*(q:ℝ)/ρ+5*q/ρ < ∑ _ ∈ S, (1:ℝ) by
      rw [← add_div,div_lt_iff₀ hr,sum_const,nsmul_eq_mul,mul_one]
      linarith)
  obtain ⟨T,hs,hn,_,hl,hu⟩ := Peel.select (atSide p false) (atSide p true) (fun _ => 1)
    (due S p ρ false) (due S p ρ true) S (h₀ false) (h₀ true) ht
  refine ⟨T,hs,hn,?_⟩
  intro b s hp
  have he : due S p ρ b s ≤ Peel.degree (atSide p b) (fun _ => 1) T s := by
    cases b
    · exact hl _ hp
    · exact hu _ hp
  rw [total_one _ (fun _ => rfl),mul_comm]
  exact (div_le_iff₀ hr).mp he

end Turaudit.Small
