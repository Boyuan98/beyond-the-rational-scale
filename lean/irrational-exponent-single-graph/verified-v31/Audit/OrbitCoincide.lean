module

public import Audit.OrbitCost

/-! Coincidence of cyclic orbits is symmetric, even with stabilizers. A fixed shift determines the entire preimage. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.OrbitRows
open Finset Level Freedom
open scoped Classical
variable {k : ℕ} {K : Type} [NeZero k]

omit [NeZero k] in
theorem flat_injective : Function.Injective (flatten (k:=k) (R:=K)) := by
  intro x y h
  funext i
  exact Prod.ext (congrFun h (i,false)) (congrFun h (i,true))

theorem tuple_shift {x y : Level.Blocks k K} {t : Fin k} :
    tuple x t=tuple y 0 ↔ shift t x=y := by
  have h : shift 0 y=y := funext fun j => by simp [shift]
  rw [tuple,tuple,h,flat_injective.eq_iff]

theorem reverse {x y : Level.Blocks k K} {t : Fin k} (h : tuple x t=tuple y 0) :
    tuple y (-t)=tuple x 0 := by
  rw [tuple_shift] at h ⊢
  rw [←h]
  funext j
  simp only [shift,←add_assoc,add_neg_cancel,zero_add]

def Meets (x y : Level.Blocks k K) := ∃ t, tuple x t=tuple y 0

theorem Meets.symm {x y : Level.Blocks k K} (h : Meets x y) : Meets y x := by
  obtain ⟨t,ht⟩ := h
  exact ⟨_,reverse ht⟩

theorem finite_meets (x : Level.Blocks k K) : {y | Meets y x}.Finite := by
  apply (Set.finite_range (fun t => shift t x)).subset
  intro y hy
  obtain ⟨t,h⟩ := Meets.symm hy
  exact ⟨t,tuple_shift.mp h⟩

end Turaudit.OrbitRows
