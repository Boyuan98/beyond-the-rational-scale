module

public import Audit.SliceDiagonal
public import Mathlib.LinearAlgebra.Vandermonde

/-! Over a field already containing m distinct arguments and their evaluations, interpolation recovers every coefficient. This form also works in positive characteristic. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Fibre
open Finset Freedom OrbitRows Slice
open scoped Classical
variable {F K R L : Type} [Field F] [Field K] [Algebra F K] [CommRing R] [CommRing L]
    {m k b n : ℕ}

def eval (c : Fin m → R) (x : R) := ∑ j, x^j.val*c j

theorem eval_map (g : R →+* L) (c : Fin m → R) (x : R) :
    g (eval c x)=eval (g ∘ c) (g x) := by simp [eval]

theorem eval_mem (D : IntermediateField F K) (c : Fin m → K) (x : K)
    (hc : ∀ j, c j∈D) (hx : x∈D) : eval c x∈D :=
  sum_mem fun j _ => mul_mem (pow_mem hx _) (hc j)

theorem interpolation (s : Finset K) (c x : Fin m → K) (hx : Function.Injective x)
    (hu : ∀ i, x i∈span F s) (he : ∀ i, eval c (x i)∈span F s) :
    ∀ j, c j∈span F s := by
  let u := fun i => (⟨_,hu i⟩ : span F s)
  have hi : Function.Injective u := fun _ _ e => hx (congrArg Subtype.val e)
  have h := Matrix.linearIndependent_rows_of_det_ne_zero
    (Matrix.det_vandermonde_ne_zero_iff.mpr hi)
  obtain ⟨t,ht,hc⟩ := (equations s c (Matrix.vandermonde u) h he).2
  rw [Nat.sub_self,Nat.le_zero,card_eq_zero] at ht
  rw [ht,union_empty] at hc
  exact fun j => hc ⟨j,rfl⟩

abbrev Coef (k b m : ℕ) := Fin b × Fin k × Fin m

def run (p : Coef k b m → R) (u : Fin k → R) (i : Fin b) (j : Fin k) :=
  eval (fun l => p (i,j,l)) (u j)

theorem run_map (g : R →+* L) (p : Coef k b m → R) (u : Fin k → R) (i : Fin b) :
    g ∘ run p u i=run (g ∘ p) (g ∘ u) i :=
  funext fun _ => eval_map g _ _

def Fits (a : Param k n → K) (d : Frame k K) (t : Fin 117 → K)
    (p : Coef k b m → K) (u : Fin k → K) := ∀ i, Lands a d t (run p u i)

end Turaudit.Fibre
