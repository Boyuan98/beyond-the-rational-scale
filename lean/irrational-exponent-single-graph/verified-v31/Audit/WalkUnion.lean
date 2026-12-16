module

public import Audit.WalkPositions
public import Audit.DartWord

/-! A finite union bound on sorted pairs of positions. The root of a
closed walk occurs at a single position. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Walk
open Finset Matrix Reflect
open scoped Classical
variable {V E L M : Type*} [Fintype V] [DecidableEq V] [Fintype E]
  {n : ℕ} (W : E → Mat V)

def Good (lab : E → Finset L) (d : Fin n → E) :=
  ∀ i j : Fin n, i < j → Disjoint (lab (d i)) (lab (d j))

def loss (lab : E → Finset L) (i j : Fin n) (d : Fin n → E) : ℝ :=
  if i < j ∧ ¬Disjoint (lab (d i)) (lab (d j)) then trace (word W d) else 0

def bill (lab : E → Finset L) (i j : Fin n) := ∑ d, loss W lab i j d

variable {W}

omit [Fintype E] in
theorem loss_nn (hn : ∀ e, Nonneg (W e)) (lab : E → Finset L)
    (i j : Fin n) (d : Fin n → E) : 0 ≤ loss W lab i j d := by
  unfold loss
  split
  · exact weight_nonneg hn d
  · exact le_rfl

theorem bill_le [Fintype L] (hn : ∀ e, Nonneg (W e)) (lab : E → Finset L) (i j : Fin n) :
    bill W lab i j ≤ ∑ a, marked W i j (fun e => a ∈ lab e) := by
  unfold bill marked
  simp only [sum_filter]
  rw [Finset.sum_comm (s:=univ (α:=L))]
  apply sum_le_sum
  intro d _
  have hnn (a : L) (_ : a ∈ univ) :
      0 ≤ if a ∈ lab (d i) ∧ a ∈ lab (d j) then trace (word W d) else 0 := by
    split
    · exact weight_nonneg hn d
    · exact le_rfl
  unfold loss
  split
  · next h =>
    obtain ⟨a,h₁,h₂⟩ := not_disjoint_iff.mp h.2
    apply le_trans _ (single_le_sum hnn (mem_univ a))
    rw [ite_eq_left (And.intro h₁ h₂)]
  · exact sum_nonneg hnn

theorem no_bill (lab : E → Finset L) {i j : Fin n} (hij : ¬i<j) :
    bill W lab i j = 0 := by simp [bill,loss,hij]

omit [Fintype E] in
theorem pays (hn : ∀ e, Nonneg (W e)) (lab : E → Finset L)
    (d : Fin n → E) (h : ¬Good lab d) :
    trace (word W d) ≤ ∑ i : Fin n, ∑ j : Fin n, loss W lab i j d := by
  unfold Good at h
  push Not at h
  obtain ⟨i,j,hij,hno⟩ := h
  apply le_trans _ (single_le_sum (s:=univ) (f:=fun x => ∑ y, loss W lab x y d)
    (fun x _ => sum_nonneg fun y _ => loss_nn hn lab x y d) (mem_univ i))
  apply le_trans _ (single_le_sum (s:=univ) (f:=fun y => loss W lab i y d)
    (fun y _ => loss_nn hn lab i y d) (mem_univ j))
  simp [loss,hij,hno]

theorem total_bill (lab : E → Finset L) {C : ℝ} (h : ∀ i j : Fin n, bill W lab i j ≤ C) :
    (∑ d : Fin n → E, ∑ i : Fin n, ∑ j : Fin n, loss W lab i j d) ≤ (n:ℝ)^2*C := by
  rw [Finset.sum_comm]
  have ht : (∑ _ : Fin n, ∑ _ : Fin n, C) = (n:ℝ)^2*C := by simp [sq,_root_.mul_assoc]
  rw [← ht]
  apply sum_le_sum
  intro i _
  rw [Finset.sum_comm]
  exact sum_le_sum fun j _ => h i j

theorem union (hn : ∀ e, Nonneg (W e)) {src dst : E → V}
    (hp : ∀ e x y, W e x y ≠ 0 → src e=x ∧ dst e=y)
    (lab : E → Finset L) (tags : E → Finset M) {C : ℝ}
    (h₁ : ∀ i j : Fin n, bill W lab i j ≤ C)
    (h₂ : ∀ i j : Fin n, bill W tags i j ≤ C)
    (ht : 2*(n:ℝ)^2*C < trace ((∑ e, W e)^n)) :
    ∃ d : Fin n → E, follows src dst d ∧ Good lab d ∧ Good tags d := by
  by_contra h
  rw [← total] at ht
  have hu : ∀ d : Fin n → E, trace (word W d) ≤
      (∑ i, ∑ j, loss W lab i j d) + (∑ i, ∑ j, loss W tags i j d) := by
    intro d
    have ha := sum_nonneg (s:=univ) (fun i _ =>
      sum_nonneg (s:=univ) (fun j _ => loss_nn hn lab i j d))
    have hb := sum_nonneg (s:=univ) (fun i _ =>
      sum_nonneg (s:=univ) (fun j _ => loss_nn hn tags i j d))
    by_cases hz : trace (word W d)=0
    · exact hz.trans_le (add_nonneg ha hb)
    by_cases hl : Good lab d
    · have hf : ¬ Good tags d := fun hg => h ⟨d,as_closed hp hz,hl,hg⟩
      exact (pays hn tags d hf).trans (le_add_of_nonneg_left ha)
    · exact (pays hn lab d hl).trans (le_add_of_nonneg_right hb)
  have hsum := sum_le_sum (s:=univ) (fun d _ => hu d)
  rw [sum_add_distrib] at hsum
  linarith [total_bill lab h₁,total_bill tags h₂]

end Turaudit.Walk
