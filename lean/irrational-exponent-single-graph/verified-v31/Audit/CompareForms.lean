module

public import Audit.CompareBound

/-! Three products of two differences suffice. Expand each with signs +, −, −, +. The first coefficient acts on the first index and the sum of the other two acts on the second index. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Compare
open Finset Catalog
open scoped Classical
variable {U Z I : Type} {f : Labels U Z} {b : Bool} {p q : U × U} {x y : U}
    {S : Finset (Atom U)} {n m k : ℕ} {w : World U} {P Q R : World U → Prop}
variable {o : U} {B : Finset U} {j : ℕ} {Λ : ℝ}
variable {V : Finset U} {c d : U}

abbrev Pair {U : Type} (V : Finset U) := ↥V × ↥V
abbrev Quad {U : Type} (V : Finset U) := Pair V × Pair V
abbrev Form {U : Type} (V : Finset U) := Fin 3 → Quad V

def World.step (w : World U) (c : U) (p : Pair V) :=
  w.g c p.1.val-w.g c p.2.val

def World.coeff (w : World U) (c : U) (q : Quad V) := w.step c q.1*w.step c q.2

def World.bottom (w : World U) (c : U) (a : Form V) := w.coeff c (a 0)
def World.top (w : World U) (c : U) (a : Form V) := w.coeff c (a 1)+w.coeff c (a 2)

def World.linear (w : World U) (c : U) (a : Form V) (p : Pair V) :=
  w.bottom c a*w.X p.1.val+w.top c a*w.X p.2.val

def four (q : Quad V) : Fin 4 → Mono V :=
  ![(false,q.1.1,q.2.1),(true,q.1.1,q.2.2),(true,q.1.2,q.2.1),(false,q.1.2,q.2.2)]

def expand (a : Form V) : ArrayOf V := fun i => four (a i.1) i.2

theorem coeff_expand (w : World U) (c : U) (q : Quad V) (x : U) :
    (∑ i, w.mono c (four q i) x)=w.coeff c q*w.X x := by
  simp [Fin.sum_univ_four,World.mono,four,World.coeff,World.step,sign]
  ring

variable [Fintype U]

def inputs (hg : Good f Λ B c V) (p : Pair V) : Inputs B :=
  fun i => selected hg (if i.1=0 then p.1 else p.2)

theorem total_eq (hg : Good f Λ B c V) (w : World U) (a : Form V) (p : Pair V) :
    w.total c (expand a) (inputs hg p)=w.linear c a p := by
  rw [World.total,Fintype.sum_prod_type]
  change (∑ i : Fin 3, ∑ j, w.mono c (four (a i) j)
    (if i=0 then p.1 else p.2).val)=_
  simp only [coeff_expand,Fin.sum_univ_three,World.linear,World.bottom,World.top]
  norm_num
  ring

def Packed.classify (D : Packed f Λ V c) (a : Form V) (p : Pair V) :=
  bundle D.shifts D.sums (expand a) (inputs D.good p)

theorem Packed.detect (D : Packed f Λ V c) {a : Form V} {p q : Pair V}
    (he : D.classify a p=D.classify a q) :
    Cost f 506 (fun w => w.linear c a p=w.linear c a q) := by
  apply (collision D.shifts D.sums (a:=expand a) (x:=inputs D.good p) (y:=inputs D.good q) he).map
  intro w hw
  rwa [total_eq,total_eq] at hw

end Turaudit.Compare
