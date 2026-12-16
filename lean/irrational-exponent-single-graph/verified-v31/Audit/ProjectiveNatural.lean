module

public import Audit.ProjectiveClear

/-! All cleared expressions commute with base change. In this calculation the coefficients and images may lie in arbitrary commutative rings. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Projective
open Finset Matrix Level OrbitRows Separation
open scoped Classical
variable {k n d : ℕ} {K R S : Type} [Field K] [CommRing R] [CommRing S]

theorem act_map (g : R →+* S) (A : Maps k R) (x : Columns k R) :
    send g (act A x)=act (change g A) (send g x) :=
  funext fun j => funext fun i => g.map_mulVec (A j) (x j) i

theorem lifted_map (g : R →+* S) (x : Columns k R) (t : Fin k) (l : Option (Coord k)) :
    g (lifted x t l)=lifted (send g x) t l := by
  cases l <;> simp [lifted,denom,send]

theorem cleared_map (g : R →+* S) (a : Param k n → R) (x : Columns k R) (u : Fin 117 → R)
    (i : Fin 117) :
    g (cleared a x u i)=cleared (g ∘ a) (send g x) (g ∘ u) i := by
  simp only [cleared,term,map_sub,map_pow,map_mul,map_sum,map_prod,lifted_map,
    Function.comp_apply]
  simp only [denom,map_prod,send]

theorem regular_map {L : Type} [Field L] (g : K →+* L) {A : Maps k K} (h : Regular A) :
    Regular (change g A) := by
  intro j
  rw [change,←g.map_det]
  exact (map_ne_zero_iff g g.injective).mpr (h j)

theorem open_map {L : Type} [Field L] (g : K →+* L) {x : Columns k K} (h : Open x) :
    Open (send g x) := fun i => (map_ne_zero_iff g g.injective).mpr (h i)

end Turaudit.Projective
