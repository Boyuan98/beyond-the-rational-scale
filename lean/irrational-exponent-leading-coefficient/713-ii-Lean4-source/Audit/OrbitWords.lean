module

public import Audit.FreedomLinear
public import Audit.LevelShift

/-! A finite coefficient space of products of coordinate functions. A blank letter contributes the constant one. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.OrbitRows
open Finset Level Freedom
open scoped Classical
variable {I H K : Type} {n : ℕ} [CommRing K]

abbrev Word (I : Type) (n : ℕ) := Fin n → Option I

def letter (x : I → K) : Option I → K
  | none => 1
  | some j => x j

def weight (x : I → K) (w : Word I n) := ∏ j, letter x (w j)

theorem blank (x : I → K) : weight x (fun _ : Fin n => none)=1 := by
  simp [weight,letter]

theorem cons (x : I → K) (j : Option I) (w : Word I n) :
    weight x (Fin.cons j w:Word I (n+1))=letter x j*weight x w := by
  simp [weight,Fin.prod_univ_succ]

def row [Fintype H] (x : H → I → K) (w : Word I n) := ∑ t, weight (x t) w

variable [Fintype H]

def Moments (x : H → I → K) (a : H → K) (n : ℕ) :=
  ∀ w : Word I n, (∑ h, a h*weight (x h) w)=0

theorem cut {x : H → I → K} {a : H → K} (h : Moments x a (n+1)) (j : I) (b : K) :
    Moments x (fun i => a i*(x i j-b)) n := by
  intro w
  have hp := h (Fin.cons (some j) w)
  have hq := h (Fin.cons none w)
  simp only [cons,letter,one_mul] at hp hq
  calc
    _ = (∑ i, a i*(x i j*weight (x i) w)) - b*(∑ i, a i*weight (x i) w) := by
      rw [mul_sum,←sum_sub_distrib]
      exact sum_congr rfl fun i _ => by ring
    _ = 0 := by rw [hp,hq,mul_zero,sub_zero]

end Turaudit.OrbitRows
