module

public import Audit.RichLineSeen

/-! Two arrays of homogeneous affine-linear forms on the same input. Both levels are independent common parameters. All three rows, including the denominator, are recorded before taking a chart. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Separation
open Finset Level Freedom OrbitRows
open scoped Classical
variable {k n d N : ℕ} {R S K F : Type} [CommRing R] [CommRing S] [Field K] [Field F] [Algebra F K]

abbrev Indices (k : ℕ) := Fin k × Fin 3 × Option (Coord k)
abbrev Shared (k : ℕ) := Bool × (Indices k ⊕ Fin 117)
abbrev Pair (k : ℕ) (R : Type) := Shared k → R
abbrev Input (k : ℕ) (R : Type) := Coord k → R
abbrev Columns (k : ℕ) (R : Type) := Fin k → Fin 3 → R

def coeff (b : Pair k R) (e : Bool) (j : Fin k) (r : Fin 3) (l : Option (Coord k)) :=
  b (e,.inl (j,r,l))

def target (b : Pair k R) (e : Bool) (i : Fin 117) := b (e,.inr i)

def out (b : Pair k R) (z : Input k R) (e : Bool) : Columns k R :=
  fun j r => coeff b e j r none + ∑ l, coeff b e j r (some l)*z l

def send (f : R →+* S) (x : Columns k R) : Columns k S :=
  fun j r => f (x j r)

def minor (x y : Columns k R) (j : Fin k) (r s : Fin 3) := x j r*y j s-x j s*y j r

def Parallel (x y : Columns k R) := ∀ j r s, minor x y j r s=0

def InputFree (b : Pair k R) := ∀ e z w, Parallel (out b z e) (out b w e) → z=w

def offset [NeZero k] (x : Columns k R) (t : Fin k) : Columns k R :=
  fun j => x (t+j)

def Distinct [NeZero k] (b : Pair k R) :=
  ∀ t, ∃ z, ¬Parallel (offset (out b z false) t) (out b z true)

def Valid [NeZero k] (b : Pair k R) := InputFree b ∧ Distinct b

theorem out_map (g : R →+* S) (b : Pair k R) (z : Input k R) (e : Bool) :
    send g (out b z e)=out (g ∘ b) (g ∘ z) e := by
  funext j r
  simp [send,out,coeff]

theorem minor_map (g : R →+* S) (x y : Columns k R) (j : Fin k) (r s : Fin 3) :
    g (minor x y j r s)=minor (send g x) (send g y) j r s := by
  simp [send,minor]

theorem offset_map [NeZero k] (g : R →+* S) (x : Columns k R) (t : Fin k) :
    send g (offset x t)=offset (send g x) t := rfl

end Turaudit.Separation
