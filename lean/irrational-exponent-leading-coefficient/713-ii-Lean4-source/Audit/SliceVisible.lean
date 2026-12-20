module

public import Audit.SliceLines

/-! The open-chart test is a bounded formula even with poles. Its inverse coordinates are quantified by equations, never silently canceled. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Slice
open Finset Level Freedom OrbitRows
open scoped Classical
variable {k n : ℕ} {R S K : Type} [CommRing R] [CommRing S] [Field K]

def scaled (d : Frame k R) (u b : Fin k → R) : Level.Blocks k R :=
  fun j => (atLine d u j 0*b j,atLine d u j 1*b j)

theorem scaled_map (g : R →+* S) (d : Frame k R) (u b : Fin k → R) :
    via g (scaled d u b)=scaled (g ∘ d) (g ∘ u) (g ∘ b) := by
  funext j
  simp [via,scaled,atLine]

theorem lands_iff (a : Param k n → K) (d : Frame k K) (t : Fin 117 → K) (u : Fin k → K) :
    Lands a d t u ↔ ∃ b : Fin k → K, (∀ j, atLine d u j 2*b j=1) ∧
      ∀ i, energy a (scaled d u b) i=t i := by
  have he : imageOf d u=scaled d u (fun j => (atLine d u j 2)⁻¹) := by
    funext j
    simp [imageOf,scaled,div_eq_mul_inv]
  constructor
  · rintro ⟨h,hg⟩
    exact ⟨_,fun j => mul_inv_cancel₀ (h j),fun i => congrFun (he ▸ hg) i⟩
  rintro ⟨b,hb,h⟩
  have hv : Affine d u := fun j => left_ne_zero_of_mul_eq_one (hb j)
  have hh : b=fun j => (atLine d u j 2)⁻¹ := funext fun j =>
    mul_left_cancel₀ (hv j) ((hb j).trans (mul_inv_cancel₀ (hv j)).symm)
  exact ⟨hv,by rw [he,←hh];exact funext h⟩

theorem proper_visible (d : Frame k R) :
    QE.Visible fun w : QE.Env R => Proper (w.φ ∘ d) := by
  apply (QE.all fun j => QE.any fun b => (QE.atom (minor d j b)).not).iff
  intro w
  simp [Proper,minor]

theorem visible (a : Param k n → R) (d : Frame k R) (t : Fin 117 → R) (u : Fin k → R) :
    QE.Visible fun w : QE.Env R => Lands (w.φ ∘ a) (w.φ ∘ d) (w.φ ∘ t) (w.φ ∘ u) := by
  let P : QE.Family R (Fin k) := fun _ _ _ f b =>
    (∀ j, atLine (f ∘ d) (f ∘ u) j 2*b j=1) ∧
    ∀ i, energy (f ∘ a) (scaled (f ∘ d) (f ∘ u) b) i=f (t i)
  have h : QE.Definable P := by
    intro S _ g b
    let x := scaled (g ∘ d) (g ∘ u) b
    have ht := QE.all fun j => QE.atom (atLine (g ∘ d) (g ∘ u) j 2*b j-1)
    have hy := QE.all fun i => QE.atom (energy (g ∘ a) x i-g (t i))
    apply (ht.and hy).iff
    intro w
    simp only [P,x,map_sub,map_one,map_mul,energy_map,scaled_map,sub_eq_zero]
    simp [atLine,Function.comp_def]
  exact h.some.iff (fun w => (lands_iff ..).symm)

end Turaudit.Slice
