module

public import Audit.CycleRace

/-! The exact 7 and 5 in the finite comparison give both the score and the 5/12 loss for the selected row band. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.CycleGroup
open Finset SimpleGraph Rect High Pairing Cubic Filter PowScale Real Topology
open scoped Classical
variable {X : ℕ → Type*} [∀ i, Fintype (X i)] {b : Base}
variable {E Y : ℕ → Type*} [∀ i, Fintype (E i)] [∀ i, Fintype (Y i)] {n m R : ℕ → ℕ}
    {hn : ∀ i, R0.Legal (n i)} {F : ∀ i, E i → Y i → Prop}
    {J : ∀ i, SimpleGraph (X i)}
variable {φ : ℕ → ℕ} {H I : ∀ i, Reln (X i)} {a d j : ℕ → ℕ} {r s κ : ℝ}

def expense (I : ∀ i, Reln (X i)) (a d : ℕ → ℕ) :=
  fun i => (4*bins (Fintype.card (X i))*count I a d i)^12

theorem expense_upper (hv : Ambient hn F J b m R)
    (hc : UpperRate b (count I a d) (4+κ)) : UpperRate b (expense I a d) (12*(4+κ)) := by
  apply ((((fixedUpper b 4).mul hv.size.bins).mul hc).pow 12).relax
  push_cast;linarith

theorem Race.score (h : Race b J H j I a d) (hv : Ambient hn F J b m R)
    (hd : LowerRate b (wall ∘ d) s) (hc : UpperRate b (count I a d) (4+κ)) :
    (1-Large.lam)/3 ≤ κ-Large.lam*s := by
  have hh := ((h.scale.pow 7).mul (h.many.pow 12)).mul (hd.pow 5)
  have hw := hh.compare ((expense_upper hv hc).sub
    ((h.best.and h.start).mono fun _ hi => hi.1.original.charge hi.2))
  push_cast at hw
  unfold Large.lam
  linarith only [hw]

theorem Race.budget (h : Race b J H j I a d) (hv : Ambient hn F J b m R)
    (ha : LowerRate b (wall ∘ a) r) (hd : LowerRate b (wall ∘ d) s)
    (hc : UpperRate b (count I a d) (4+κ)) :
    UpperRate b (mass I a) (4+κ+Large.loss r s-r) := by
  apply UpperRate.root (j:=12) (a:=(4+κ+Large.loss r s-r)*(12:ℕ)) _ (by decide) le_rfl
  apply (expense_upper hv hc).div _ ((ha.pow 7).mul (hd.pow 5))
  · unfold Large.loss Large.lam
    push_cast
    linarith
  · filter_upwards [h.best,h.nonempty] with i hi hp
    have hs : 0<a i := slot_pos ((card_pos.mp hp).mono (filter_subset _ _))
    rw [mul_right_comm]
    exact hi.selected.charge hs

theorem Race.pairs (h : Race b J H j I a d) (hv : Ambient hn F J b m R)
    (ha : LowerRate b (wall ∘ a) r) (hd : LowerRate b (wall ∘ d) s)
    (hc : UpperRate b (count I a d) (4+κ)) :
    UpperRate b (fun i => (band (I i) (a i)).card) (4+κ+Large.loss r s-2*r) := by
  apply ((fixedUpper b 2).mul (h.budget hv ha hd hc)).div _ ha (by linarith)
  exact Eventually.of_forall fun i => frames_cap _ _

end Turaudit.CycleGroup
