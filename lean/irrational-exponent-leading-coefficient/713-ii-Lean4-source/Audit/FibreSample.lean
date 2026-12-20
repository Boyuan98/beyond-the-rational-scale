module

public import Audit.FibreActive

/-! Sample m points with pairwise distinct values on every active coordinate. Their selected coordinates contribute m independent parameters beyond the original polynomial coefficients. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Fibre
open Finset Freedom OrbitRows Slice
open scoped Classical
variable {k n b m : ℕ} {K F : Type} [Field K] [Field F] [Algebra F K]
    {q : Setup k n → K} {p : Coef k b m → K}
    {J : Finset (Fin k)} {c : Fin k → K}

def record (P : (Fin k → K) → Prop) (x : Fin k → K) (y : Unit → K) :=
  P x ∧ ∃ i, y ()=x i

theorem Active.supply [IsAlgClosed K] (hr : Room F K) (h : Active (works q p) J c) :
    Freedom.Supply F (record (Box (works q p) J c)) (Clash J) := by
  intro s t _
  let T := (h.excluded t).toFinset
  let V := T.biUnion vals
  obtain ⟨u,hu,i,hz⟩ := (box_parametric n b m J).fresh hr
    (Sum.elim (Sum.elim q p) c) h.1 (s∪V)
  have ht : u∉T := by
    intro ht
    exact hz (mem F (mem_union_right _ (mem_biUnion.mpr ⟨u,ht,mem_vals u i⟩)))
  refine ⟨u,fun _ => u i,⟨hu,i,rfl⟩,?_,?_⟩
  · apply algebraicIndependent_unique_type_iff.mpr
    intro he
    exact hz (mono F subset_union_left (closed_mem he))
  intro v hv
  have he : ¬Clash J u v := fun hh =>
    ht ((h.excluded t).mem_toFinset.mpr ⟨hu,v,hv,hh⟩)
  exact ⟨he,fun ⟨j,hj,heq⟩ => he ⟨j,hj,heq.symm⟩⟩

theorem Active.sample [IsAlgClosed K] (hr : Room F K) (h : Active (works q p) J c)
    (hp : AlgebraicIndependent F p) :
    ∃ (x : Fin m → Fin k → K) (y : Fin m → Unit → K),
      (∀ i, record (Box (works q p) J c) (x i) (y i)) ∧
      (∀ j∈J, Function.Injective (fun i => x i j)) ∧
      AlgebraicIndependent F (Sum.elim (Function.uncurry y) p) := by
  obtain ⟨x,y,hx,hy,he⟩ := Freedom.sample (h.supply hr) hp m
  exact ⟨x,y,hx,fun j hj i l hu => hy i l ⟨j,hj,hu⟩,he⟩

end Turaudit.Fibre
