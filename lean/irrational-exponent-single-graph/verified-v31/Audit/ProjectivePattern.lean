module

public import Audit.ProjectiveNatural
public import Audit.BasisSample

/-! A pattern in the unknown matrices and level with coefficients in the polynomial ring on the point coordinates. Support is measured before specializing the point or the characteristic. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Projective
open Finset Matrix Level OrbitRows Separation
open scoped Classical
variable {k n d : ℕ} {K R S : Type} [Field K] [CommRing R] [CommRing S]
open BasisTest MvPolynomial

abbrev Coords (k : ℕ) := Fin k × Fin 3
abbrev Unknown (k : ℕ) := (Fin k × Fin 3 × Fin 3) ⊕ Fin 117

def coords (x : Columns k R) : Coords k → R := Function.uncurry x

def params (A : Maps k R) (t : Fin 117 → R) : Unknown k → R :=
  Sum.elim (fun i => A i.1 i.2.1 i.2.2) t

def matrices (b : Unknown k → R) : Maps k R :=
  fun j => Matrix.of fun r s => b (.inl (j,r,s))

def level (b : Unknown k → R) := b ∘ Sum.inr

def pattern (f : Param k n → ℤ) : Fin 117 → Pattern (Coords k) (Unknown k) :=
  let W := Pattern (Coords k) (Unknown k)
  let x : Columns k W := fun j i => MvPolynomial.C (X (j,i))
  cleared (Int.castRingHom W ∘ f) (act (matrices X) x) (level X)

theorem at_pattern (f : Param k n → ℤ) (x : Columns k K) (A : Maps k K) (t : Fin 117 → K)
    (i : Fin 117) :
    specialized (coords x) (params A t) (pattern f i) =
      cleared (Int.castRingHom K ∘ f) (act A x) t i := by
  let W := Pattern (Coords k) (Unknown k)
  let g : W →+* K := specialized (coords x) (params A t)
  let y : Columns k W := fun j i => MvPolynomial.C (X (j,i))
  have hm : change g (matrices X)=A := by
    funext j
    ext r s
    exact eval₂Hom_X' (QE.value (coords x)) (params A t) (.inl (j,r,s))
  have hx : send g y=x := by
    funext j i
    exact (eval₂Hom_C (QE.value (coords x)) (params A t) (X (j,i))).trans
      (QE.value_X _ _)
  have ht : g ∘ level X=t := funext fun i =>
    eval₂Hom_X' (QE.value (coords x)) (params A t) (.inr i)
  have hf : g ∘ (Int.castRingHom W ∘ f)=Int.castRingHom K ∘ f := by
    funext j
    simp
  change g (cleared (Int.castRingHom W ∘ f) (act (matrices X) y) (level X) i)=_
  rw [cleared_map,act_map,hf,hm,hx,ht]

end Turaudit.Projective
