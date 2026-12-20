module

public import Audit.SymbolSyntax

/-! Express all three binary operations using exactly three difference-product blocks. The last block for multiplication has identically zero value. Both denominators are charged before clearing them. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Symbols
open Finset Compare
open scoped Classical
variable {U Z Y : Type} {f : Compare.Labels U Z} {V : Finset U}
    {w : World U} {c : U} {p q : Pair V} {m n : ℕ}
variable {r s t : Sym V} {a : Form V}

inductive Op where
  | plus | minus | times

def calcOp {K : Type} [Field K] (b : Op) (x y : K) :=
  match b with
  | .plus => x+y
  | .minus => x-y
  | .times => x*y

def form (b : Op) (r s : Sym V) : Form V := match b with
  | .plus => ![(den r,den s),(num r,den s),(num s,den r)]
  | .minus => ![(den r,den s),(num r,den s),((num s).swap,den r)]
  | .times => ![(den r,den s),(num r,num s),(((num r).1,(num r).1),den s)]

theorem step_swap (w : World U) (c : U) (p : Pair V) :
    w.step c (p.swap) = -w.step c p := by simp [World.step]

theorem bottom (w : World U) (c : U) (b : Op) (r s : Sym V) :
    w.bottom c (form b r s)=w.step c (den r)*w.step c (den s) := by
  cases b <;> rfl

theorem top (w : World U) (c : U) (b : Op) (r s : Sym V)
    (hr : diff w (den r)≠0) (hs : diff w (den s)≠0) :
    w.top c (form b r s)/w.bottom c (form b r s)=calcOp b (eval w r) (eval w s) := by
  rw [bottom,as_ratio w c r,as_ratio w c s]
  have hu := step_nz c hr
  have hv := step_nz c hs
  cases b
  · change (w.step c (num r)*w.step c (den s)+w.step c (num s)*w.step c (den r))/_ =
      w.step c (num r)/w.step c (den r)+w.step c (num s)/w.step c (den s)
    field_simp
  · change (w.step c (num r)*w.step c (den s)+w.step c (num s).swap*w.step c (den r))/_ =
      w.step c (num r)/w.step c (den r)-w.step c (num s)/w.step c (den s)
    rw [step_swap]
    field_simp
    ring
  · change (w.step c (num r)*w.step c (num s)+
      w.step c ((num r).1,(num r).1)*w.step c (den s))/_ =
      w.step c (num r)/w.step c (den r)*(w.step c (num s)/w.step c (den s))
    rw [show w.step c ((num r).1,(num r).1)=0 by simp [World.step],zero_mul,add_zero,div_mul_div_comm]

theorem nonzero (f : Compare.Labels U Z) (c : U) (b : Op) (r s : Sym V) :
    Cost f 2 (fun w => w.bottom c (form b r s)≠0 ∧
      w.top c (form b r s)/w.bottom c (form b r s)=calcOp b (eval w r) (eval w s)) := by
  apply ((defined f r).both (defined f s)).map
  intro w h
  exact ⟨by rw [bottom];exact mul_ne_zero (step_nz c h.1) (step_nz c h.2),top w c b r s h.1 h.2⟩

end Turaudit.Symbols
