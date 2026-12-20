module

public import Audit.SymbolReduce

/-! Define a relation by existence of a small positive decision. Reduction of a difference gives either such a witness or a small negative decision. Consistency excludes conflicts, even if witnesses use unrelated representatives. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Symbols
open Finset Compare
open scoped Classical
variable {U Z Y : Type} {f : Compare.Labels U Z} {V : Finset U}
    {w : World U} {c : U} {p q : Pair V} {m n : ℕ}
variable {r s t : Sym V} {a : Form V}

def Same (f : Compare.Labels U Z) (r s : Sym V) :=
  Cost f 512 (fun w => eval w r=eval w s)

theorem Same.refl (f : Compare.Labels U Z) (r : Sym V) : Same f r r :=
  Cost.empty (fun _ => rfl)

theorem Same.symm (h : Same f r s) : Same f s r :=
  Cost.map h (fun _ hh => hh.symm)

variable [Fintype Y] (D : Data f V Y)
include D

theorem decision (r s : Sym V) :
    Same f r s ∨ Cost f 512 (fun w => eval w r≠eval w s) := by
  obtain ⟨t,ht⟩ := reduce D .minus r s
  by_cases he : (num t).1=(num t).2
  · left
    apply (ht.weaken (m:=512) (by decide)).map
    intro w hw
    change eval w t=eval w r-eval w s at hw
    apply sub_eq_zero.mp
    rw [←hw]
    simp [eval,diff,he]
  · right
    apply (((ht.both (nz f he)).both (defined f t)).weaken (m:=512) (by decide)).map
    intro w h
    have hh : eval w t=eval w r-eval w s := h.1.1
    apply sub_ne_zero.mp
    rw [←hh]
    exact div_ne_zero h.1.2 h.2

theorem contrary (h : ¬Same f r s) : Cost f 512 (fun w => eval w r≠eval w s) :=
  (decision D r s).resolve_left h

theorem force (h : Cost f n (fun w => eval w r=eval w s)) (hn : n+512≤10000) :
    Same f r s := by
  by_contra hh
  obtain ⟨w,he,hne⟩ := (h.both (contrary D hh)).realize D.ok hn
  exact hne he

theorem trans (h : Same f r s) (h' : Same f s t) : Same f r t := by
  apply force D (n:=512+512) _ (by decide)
  exact (Cost.both h h').map fun _ he => he.1.trans he.2

theorem equivalence : Equivalence (Same f (V:=V)) :=
  ⟨Same.refl f,fun h => h.symm,fun h h' => trans D h h'⟩

end Turaudit.Symbols
