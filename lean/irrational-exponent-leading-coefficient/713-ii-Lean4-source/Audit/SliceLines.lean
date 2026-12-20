module

public import Audit.OrbitCost
public import Audit.QEParametric
public import Audit.QEFresh
public import Audit.FreedomSample

/-! Independent projective lines in affine charts. Properness is detected by one nonzero minor involving the denominator row in each factor. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Slice
open Finset Level Freedom OrbitRows
open scoped Classical
variable {k n : ℕ} {R K : Type} [CommRing R] [Field K]

abbrev Axis (k : ℕ) := Fin k × Bool × Fin 3
abbrev Frame (k : ℕ) (R : Type) := Axis k → R

def atLine (d : Frame k R) (u : Fin k → R) (j : Fin k) (l : Fin 3) :=
  d (j,false,l)+u j*d (j,true,l)

def index (b : Bool) : Fin 3 := if b then 1 else 0

def minor (d : Frame k R) (j : Fin k) (b : Bool) :=
  d (j,true,index b)*d (j,false,2) - d (j,false,index b)*d (j,true,2)

def Proper (d : Frame k R) := ∀ j, ∃ b, minor d j b≠0

def Affine (d : Frame k R) (u : Fin k → R) := ∀ j, atLine d u j 2≠0

def imageOf (d : Frame k K) (u : Fin k → K) : Level.Blocks k K :=
  fun j => (atLine d u j 0/atLine d u j 2,atLine d u j 1/atLine d u j 2)

def Lands (a : Param k n → K) (d : Frame k K) (t : Fin 117 → K) (u : Fin k → K) :=
  Affine d u ∧ energy a (imageOf d u)=t

theorem inject {d : Frame k K} {u v : Fin k → K} (hd : Proper d)
    (hu : Affine d u) (hv : Affine d v) (he : imageOf d u=imageOf d v) : u=v := by
  funext j
  obtain ⟨b,hb⟩ := hd j
  have h : atLine d u j (index b)/atLine d u j 2=atLine d v j (index b)/atLine d v j 2 := by
    cases b
    · exact congrArg Prod.fst (congrFun he j)
    exact congrArg Prod.snd (congrFun he j)
  have ht := (div_eq_div_iff (hu j) (hv j)).mp h
  apply sub_eq_zero.mp
  apply (mul_eq_zero.mp (show (u j-v j)*minor d j b=0 from ?_)).resolve_right hb
  unfold minor
  unfold atLine at ht
  linear_combination ht

end Turaudit.Slice
