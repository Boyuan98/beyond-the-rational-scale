module

public import Audit.MassBridge

/-! It suffices to supply large subgraphs of full rank-three incidence
models on which the owned local tests fail in BOTH orientations. The
field and its vector space may vary with either size parameter. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Wire
open SimpleGraph PG Module Selector
open scoped Classical
variable {P L A E X : Type*} {n a : ℕ} {D : Specs n A X} {t : Forest X E P L}

/-- The existential binders are inside the model class. Thus no common
characteristic or ambient vector space is required across the sequence. -/
def fieldModels (B : Family D t) : GraphClass := fun _ G =>
  ∃ (K V Q M : Type) (_ : Field K) (_ : AddCommGroup V) (_ : Module K V)
    (_ : FiniteDimensional K V) (J : Q → M → Prop) (r : Reps K V Q M),
    G ⊑ Inc.graph J ∧ finrank K V=3 ∧ (∀ x j, J x j ↔ onLine r x j) ∧
    (∀ i, ¬ Feasible B J r i) ∧ (∀ i, ¬ Feasible B (fun j x => J x j) r.dual i)

theorem fieldModels_free (ha : R0.Legal a) (B : Family D t) (hn : 0<n)
    (u : ℕ) (G : SimpleGraph (Fin u)) (hg : fieldModels B u G) : (F ha D t).Free G := by
  obtain ⟨K,V,Q,M,_,_,_,_,J,r,hsub,hd,hh,hb,hc⟩ := hg
  exact fun e => avoids_F ha B hn r hd hh hb hc (e.trans hsub)

end Turaudit.Wire
