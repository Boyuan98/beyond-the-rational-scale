module

public import Audit.SeparateAffine

/-! A coincident pair saves a parameter even when the two levels differ. At least one homogeneous minor is a nonzero polynomial over the common parameters, certified by evaluation at a possibly different input. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Separation
open Finset Level Freedom OrbitRows
open scoped Classical
variable {k n d N : ℕ} {R S K F : Type} [CommRing R] [CommRing S] [Field K] [Field F] [Algebra F K]
open MvPolynomial
variable [NeZero k]

def delta (b : Pair k R) (z : Input k R) (t j : Fin k) (r s : Fin 3) :=
  minor (offset (out b z false) t) (out b z true) j r s

theorem delta_map (g : R →+* S) (b : Pair k R) (z : Input k R)
    (t j : Fin k) (r s : Fin 3) :
    g (delta b z t j r s)=delta (g ∘ b) (g ∘ z) t j r s := by
  rw [delta,minor_map,offset_map,out_map,out_map]
  rfl

theorem vanish (b : Pair k F) (z : Input k K) (t j : Fin k) (r s : Fin 3) :
    aeval z (delta (MvPolynomial.C ∘ b) X t j r s)=
      delta (algebraMap F K ∘ b) z t j r s := by
  apply Eq.trans (delta_map (aeval z).toRingHom (MvPolynomial.C ∘ b) X t j r s)
  simp [Function.comp_def]

theorem relation {b : Pair k K} (h : Distinct b) {z : Input k K} (hz : Collision b z)
    (D : IntermediateField F K) (hb : ∀ i, b i∈D) :
    ¬AlgebraicIndependent D z := by
  intro hi
  let b' := fun i => (⟨_,hb i⟩ : D)
  obtain ⟨t,ht⟩ := hz
  obtain ⟨w,hw⟩ := h t
  apply hw
  intro j r s
  have he := vanish b' z t j r s
  have hh := algebraicIndependent_iff.mp hi _ (he.trans (ht j r s))
  exact (vanish b' w t j r s).symm.trans (by rw [hh,map_zero])

theorem saves_one {b : Pair k K} (h : Distinct b) {z : Input k K} (hz : Collision b z)
    (F : Type) [Field F] [Algebra F K] :
    Cost F (vals b) (Fintype.card (Coord k)-1) (Set.range z) :=
  dependent _ (relation h hz _ (fun i => mem F (mem_vals b i)))

end Turaudit.Separation
