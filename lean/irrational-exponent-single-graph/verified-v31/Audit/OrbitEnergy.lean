module

public import Audit.OrbitIndependent

/-! A polynomial family with independent coefficient columns, shared by every orbit. Its degrees and format are fixed in advance. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.OrbitRows
open Finset Level Freedom
open scoped Classical
variable {I R S : Type} [CommRing R] [CommRing S] {n k : ℕ}

theorem weight_map (g : R →+* S) (x : I → R) (w : Word I n) :
    g (weight x w)=weight (g ∘ x) w := by
  rw [weight,weight,map_prod]
  refine prod_congr rfl fun j _ => ?_
  cases w j <;> simp [letter]

theorem row_map {G : Type} [Fintype G] (g : R →+* S) (x : G → I → R) (w : Word I n) :
    g (row x w)=row (fun t => g ∘ x t) w := by simp [row,weight_map]

abbrev Param (k n : ℕ) := Fin 117 × Word (Coord k) n

def tuple (x : Level.Blocks k R) (t : Fin k) := flatten (shift t x)

def energy (a : Param k n → R) (x : Level.Blocks k R) (i : Fin 117) :=
  ∑ w : Word (Coord k) n, row (tuple x) w * a (i,w)

def via (g : R →+* S) (x : Level.Blocks k R) : Level.Blocks k S :=
  fun j => (g (x j).1,g (x j).2)

theorem tuple_map (g : R →+* S) (x : Level.Blocks k R) (t : Fin k) :
    g ∘ tuple x t=tuple (via g x) t := by
  funext j
  simp only [Function.comp_apply,tuple,flatten,shift,via]
  split <;> rfl

theorem energy_map (g : R →+* S) (a : Param k n → R) (x : Level.Blocks k R) (i : Fin 117) :
    g (energy a x i)=energy (g ∘ a) (via g x) i := by
  rw [energy,energy,map_sum]
  exact sum_congr rfl fun w _ => by rw [map_mul,row_map];simp only [tuple_map];rfl

def toSystem (a : Param k n → ℤ) : Level.System k :=
  fun i => ∑ w : Word (Coord k) n,
    weight (MvPolynomial.X : Coord k → MvPolynomial (Coord k) ℤ) w * MvPolynomial.C (a (i,w))

theorem score_eq (a : Param k n → ℤ) (x : Level.Blocks k R) :
    score (toSystem a) x=energy (Int.castRingHom R ∘ a) x := by
  funext i
  have h (t : Fin k) : QE.value (tuple x t) ∘ MvPolynomial.X=tuple x t :=
    funext (QE.value_X _)
  change (∑ t : Fin k, QE.value (tuple x t) (toSystem a i))=_
  simp only [toSystem,map_sum,map_mul,weight_map,h,QE.value_C,energy,row,sum_mul]
  exact sum_comm

end Turaudit.OrbitRows
