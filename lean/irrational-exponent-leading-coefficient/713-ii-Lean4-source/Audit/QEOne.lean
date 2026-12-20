module

public import Audit.QEExists

/-! Full univariate quantifier elimination. A specialization can reproduce any realized pattern of zeros on a finite set of tests, with a new bounded set of tests on the coefficients. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.QE
open Finset Polynomial
open scoped Classical
variable {R : Type} [CommRing R] {f p q : R[X]}

def Env.adjoin (w : Env R) (x : w.K) : Env R[X] where
  K := w.K
  φ := (Polynomial.evalRingHom x).comp (Polynomial.mapRingHom w.φ)

theorem Env.adjoin_eq (w : Env R) (x : w.K) (p : R[X]) :
    (w.adjoin x).φ p=(p.map w.φ).eval x := rfl

theorem pattern {S T : Finset R[X]} (h : T⊆S) :
    Visible (fun w : Env R => ∃ x, zeros S w x=T) := by
  apply (conjunction T (∏ p∈S \ T,p)).iff
  exact fun w => exists_congr fun x => (bits h w x).symm

theorem zero_pattern {S : Finset R[X]} {w z : Env R} {x : w.K} {y : z.K}
    (h : zeros S w x=zeros S z y) : Agrees S (w.adjoin x) (z.adjoin y) := by
  intro p hp
  have he := Finset.ext_iff.mp h p
  simp only [zeros,mem_filter,hp,true_and] at he
  exact he

theorem Visible.exists {P : Env R[X] → Prop} (h : Visible P) :
    Visible (fun w : Env R => ∃ x, P (w.adjoin x)) := by
  obtain ⟨S,hs⟩ := h
  choose U hu using fun T : ↥S.powerset => pattern (mem_powerset.mp T.property)
  let T := univ.biUnion U
  have forward : ∀ w z : Env R, Agrees T w z → (∃ x, P (w.adjoin x)) → ∃ y, P (z.adjoin y) := by
    rintro w z he ⟨x,hx⟩
    let c : ↥S.powerset := ⟨zeros S w x,mem_powerset.mpr (filter_subset _ _)⟩
    have hc : Agrees (U c) w z := fun r hr => he _ (mem_biUnion.mpr ⟨c,mem_univ _,hr⟩)
    obtain ⟨y,hy⟩ := (hu c w z hc).mp ⟨x,rfl⟩
    exact ⟨y,(hs _ _ (zero_pattern hy.symm)).mp hx⟩
  exact ⟨T,fun w z he => ⟨forward w z he,forward z w (fun _ ha => (he _ ha).symm)⟩⟩

end Turaudit.QE
