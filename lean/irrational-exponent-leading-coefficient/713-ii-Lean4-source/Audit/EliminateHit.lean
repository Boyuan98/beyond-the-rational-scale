module

public import Audit.EliminateTable

/-! The disjunction of scalar equations is forced by v vector equations in separated degrees. The successful disjunct and the nonvanishing coefficient may depend on the assignment. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Eliminate
open Finset Matrix
open scoped Classical
open Polynomial
variable {R K : Type} [Field R] [Field K] {v r n : ℕ} [NeZero r]

theorem hit (hv : 0<v) (A : Table v r n R) (y : R)
    (B : Row v K) (φ : R → K) (x : K)
    (hs : ∀ i : Fin v, Test A B φ (x^power r i) (y^power r i))
    (h : ∀ c : Choices v n, PolyName.via φ (candidate A y c) =
      polynomial (augmented c.2 (named φ (rows A y c.1)))) :
    PolyName.Root φ x (list A y) := by
  choose d hd he using hs
  obtain ⟨t,hn,hz⟩ := eliminate hv (named φ (rows A y d)) B x hd he
  let c : Choices v n := (d,t)
  have hp : candidate A y c≠0 := by
    intro hp
    apply hn
    rw [show polynomial (augmented t (named φ (rows A y d)))=_ from (h c).symm,hp]
    simp [PolyName.via]
  refine ⟨candidate A y c,mem_erase.mpr ⟨hp,mem_image_of_mem _ (mem_univ c)⟩,?_⟩
  rw [h c]
  exact hz

end Turaudit.Eliminate
