module

public import Audit.PerturbBranch
public import Audit.Hash

/-! Choose an affine starting polynomial for each row. This pairwise independent family is enough even with arbitrary fixed perturbations in every degree. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Perturb
open Finset Matrix Fibre Slice OrbitRows
open scoped Classical
variable {k m b D : ℕ} {R : Type} [Field R]

def start (m : ℕ) (w : (Fin b → R) × (Fin b → R)) : Rows b m R :=
  fun i l => (if l.val=0 then w.1 i else 0)+(if l.val=1 then w.2 i else 0)

def values (p : Rows b m R) (x : R) (i : Fin b) := Fibre.eval (p i) x

theorem start_eval (hm : 1<m) (w : (Fin b → R) × (Fin b → R)) (x : R) (i : Fin b) :
    values (start m w) x i=w.1 i+x*w.2 i := by
  let l : Fin m := ⟨0,by omega⟩
  let r : Fin m := ⟨1,hm⟩
  have h₀ (j : Fin m) : j.val=0 ↔ j=l := ⟨fun h => Fin.ext h,fun h => congrArg Fin.val h⟩
  have h₁ (j : Fin m) : j.val=1 ↔ j=r := ⟨fun h => Fin.ext h,fun h => congrArg Fin.val h⟩
  simp only [values,Fibre.eval,start,mul_add,sum_add_distrib,h₀,h₁,mul_ite,mul_zero]
  simp [l,r]

def offset (ζ : R) (u : Attempt k b m D) := values (tweak 0 ζ u)

theorem start_add (hm : 1<m) (w : (Fin b → R) × (Fin b → R)) (ζ : R)
    (u : Attempt k b m D) (x : R) :
    values (tweak (start m w) ζ u) x=Trials.Q (offset ζ u) w x := by
  funext i
  have hh : values (tweak (start m w) ζ u) x i=values (start m w) x i+offset ζ u x i := by
    simp [values,Fibre.eval,tweak,offset,mul_add,sum_add_distrib]
  rw [hh,start_eval hm]
  rfl

end Turaudit.Perturb
