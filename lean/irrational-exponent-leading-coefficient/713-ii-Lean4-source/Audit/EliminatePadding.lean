module

public import Audit.EliminateExchange

/-! A padding pattern keeps a given equation or uses a standard basis row in each slot. The order of the kept equations does not change. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Eliminate
open Finset Matrix
open scoped Classical
variable {K : Type} [Field K] {v : ℕ}

abbrev Tag (v : ℕ) := Fin v → Option (Fin v)

def pad (t : Tag v) (A : Fin v → Row v K) : Matrix (Fin v) (Fin v) K :=
  of fun i => (t i).elim (A i) (fun j => Pi.single j 1)

def active (t : Tag v) := univ.filter fun i => t i=none

theorem pad_unit (A : Fin v → Row v K) : pad some A=1 := by
  ext i j
  simp [pad,Pi.single_apply,Matrix.one_apply,eq_comm]

theorem eq_row {t : Tag v} {i : Fin v} (hi : t i=none) (A : Fin v → Row v K) :
    pad t A i=A i := by funext; simp [pad,hi]

theorem std_row {t : Tag v} {i j : Fin v} (hi : t i=some j) (A : Fin v → Row v K) :
    pad t A i=Pi.single j 1 := by funext; simp [pad,hi]

def changeTag (t : Tag v) (i j : Fin v) : Tag v :=
  fun l => if l=j then none else t (Equiv.swap i j l)

theorem more {t : Tag v} {i j : Fin v} (hi : t i≠none) (hj : t j≠none) :
    (active t).card < (active (changeTag t i j)).card := by
  apply Finset.card_lt_card
  constructor
  · intro l hl
    have h := (mem_filter.mp hl).2
    have h₁ : l≠j := fun e => hj (e ▸ h)
    have h₂ : l≠i := fun e => hi (e ▸ h)
    exact mem_filter.mpr ⟨mem_univ _,by rw [changeTag,ite_eq_right h₁,Equiv.swap_apply_of_ne_of_ne h₂ h₁,h]⟩
  intro hs
  have h := hs (show j∈active (changeTag t i j) by simp [active,changeTag])
  exact hj (mem_filter.mp h).2

end Turaudit.Eliminate
