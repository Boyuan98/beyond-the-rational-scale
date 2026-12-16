module

public import Audit.CompareReady
public import Mathlib.Algebra.Field.MinimalAxioms

/-! A symbol has a pair of distinct denominator indices. Evaluation makes sense in an arbitrary world. Nonvanishing is certified locally and is charged for each use. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Symbols
open Finset Compare
open scoped Classical
variable {U Z Y : Type} {f : Compare.Labels U Z} {V : Finset U}
    {w : World U} {c : U} {p q : Pair V} {m n : ℕ}

abbrev Sym {U : Type} (V : Finset U) := {a : Quad V // a.2.1≠a.2.2}

def num (r : Sym V) := r.val.1
def den (r : Sym V) := r.val.2

def diff (w : World U) (p : Pair V) := w.X p.1.val-w.X p.2.val

def eval (w : World U) (r : Sym V) := diff w (num r)/diff w (den r)

def change (p q : Pair V) : Pair V := (q.1,p.1)
def delta (p q : Pair V) : Pair V := (p.2,q.2)

def out (p q : Pair V) (h : p.2≠q.2) : Sym V := ⟨(change p q,delta p q),h⟩

theorem nz (f : Compare.Labels U Z) (h : p.1≠p.2) :
    Cost f 1 (fun w => diff w p≠0) := by
  have he : p.1.val≠p.2.val := fun e => h (Subtype.ext e)
  exact (Cost.ne he).map (fun _ hh => sub_ne_zero.mpr hh)

theorem defined (f : Compare.Labels U Z) (r : Sym V) :
    Cost f 1 (fun w => diff w (den r)≠0) := nz f r.property

theorem step_eq (w : World U) (c : U) (p : Pair V) : w.step c p=diff w p/w.X c := by
  unfold World.step World.g diff
  rw [sub_div]

theorem step_nz (c : U) (h : diff w p≠0) : w.step c p≠0 := by
  rw [step_eq]
  exact div_ne_zero h (w.nz c)

theorem as_ratio (w : World U) (c : U) (r : Sym V) :
    eval w r=w.step c (num r)/w.step c (den r) := by
  rw [step_eq,step_eq,div_div_div_cancel_right₀ (w.nz c)]
  rfl

theorem reduction (w : World U) (c : U) (a : Form V)
    (he : w.linear c a p=w.linear c a q) :
    w.bottom c a*diff w (change p q)=w.top c a*diff w (delta p q) := by
  unfold World.linear at he
  unfold diff change delta
  dsimp
  linear_combination -he

end Turaudit.Symbols
