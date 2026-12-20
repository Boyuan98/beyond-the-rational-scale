module

public import Audit.FinalGraph
public import Audit.AvoidSelector

/-! The model-side finite-list to single-graph implication. H is only
an intermediate graph. The final F has the required shape and is free
in every full incidence model in which the original tests are infeasible
in both orientations. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Glue
open SimpleGraph PG Module
open scoped Classical

variable {P L Q M U V K W : Type*} [Field K] [AddCommGroup W] [Module K W]
  {I : P → L → Prop} {J : Q → M → Prop}

def swapCopy (J : Q → M → Prop) :
    (Inc.graph (fun j x => J x j)).Copy (Inc.graph J) where
  toHom := ⟨Sum.swap,by
    rintro (x|j) (y|k)
    · exact False.elim
    · exact id
    · exact id
    · exact False.elim⟩
  injective' := fun _ _ e => by simpa using congrArg Sum.swap e

theorem ordinary (h : Inc.Embeds I J) : Inc.graph I ⊑ Inc.graph J := by
  obtain ⟨p,l,hp,hl,hi⟩ := h
  exact ⟨Inc.incidenceCopy p l hp hl hi⟩

theorem from_plane (B : Block U V) (hf : Forces B K W) (r : Reps K W Q M)
    (dim : finrank K W=3) (hall : ∀ x j, J x j ↔ onLine r x j)
    (h : Inc.Embeds (incidence B I) J) :
    Inc.Embeds I J := by
  obtain ⟨p,l,hp,hl,hi⟩ := h
  let rev := r.restrict p l hp hl
  have hit : ∀ x j, incidence B I x j → onLine rev x j :=
    fun x j e => (hall _ _).mp (hi x j e)
  refine ⟨p ∘ oldP B I,l ∘ oldL I,hp.comp (oldP_inj B I),hl.comp (oldL_inj I),?_⟩
  exact fun x j e => (hall _ _).mpr (recover B I hf rev dim hit x j e)

theorem force (B : Block U V) (hf : Forces B K W) (hf' : Forces B K (Dual K W))
    (hc : (Inc.graph I).Connected) (x : P) (r : Reps K W Q M)
    (dim : finrank K W=3) (hall : ∀ x j, J x j ↔ onLine r x j)
    (h : final B I ⊑ Inc.graph J) : Inc.graph I ⊑ Inc.graph J := by
  obtain ⟨g⟩ := h
  rcases Inc.split (final_conn B I hc x) g with e|e
  · exact ordinary (from_plane B hf r dim hall e)
  have d : finrank K (Dual K W) = 3 := Subspace.dual_finrank_eq.trans dim
  have he : ∀ j x, J x j ↔ onLine r.dual j x := fun j x => hall x j
  exact (ordinary (from_plane B hf' r.dual d he e)).trans ⟨swapCopy J⟩

end Turaudit.Glue

namespace Turaudit.Wire
open SimpleGraph PG Module Glue Selector
open scoped Classical
variable {P L A E X Q M K W : Type*} [Field K] [AddCommGroup W] [Module K W]
    [FiniteDimensional K W] {n m : ℕ} {D : Specs n A X} {t : Forest X E P L}
    {J : Q → M → Prop}

abbrev F (hm : R0.Legal m) (D : Specs n A X) (t : Forest X E P L) :=
  Glue.final (Glue.triple (Glue.small hm)) (incidence D t)

theorem shape (hm : R0.Legal m) (ht : Rooted t) (D : Specs n A X) : Shape (F hm D t) :=
  final_shape _ _ (connected D t ht) ⟨(.inl .v,.inl .A),Or.inl rfl⟩

theorem forces_H (hm : R0.Legal m) (ht : Rooted t) (D : Specs n A X)
    (r : Reps K W Q M) (dim : finrank K W=3) (hall : ∀ x j, J x j ↔ onLine r x j)
    (e : F hm D t ⊑ Inc.graph J) : H D t ⊑ Inc.graph J :=
  force _ (triple_forces _ (small_forces hm)) (triple_forces _ (small_forces hm))
    (connected D t ht) (.inl .v) r dim hall e

theorem avoids_F (hm : R0.Legal m) (B : Family D t) (hn : 0<n)
    (r : Reps K W Q M) (dim : finrank K W=3) (hall : ∀ x j, J x j ↔ onLine r x j)
    (bad : ∀ i, ¬ Feasible B J r i)
    (badDual : ∀ i, ¬ Feasible B (fun j x => J x j) r.dual i) :
    (F hm D t).Free (Inc.graph J) :=
  fun e => free B r hn dim (fun x j => (hall x j).mp) bad badDual
    (forces_H hm B.rooted D r dim hall e)

theorem legal_of_k (k : ℕ) (hk : 2 ≤ k) : R0.Legal (2*k-1) := by
  unfold R0.Legal
  omega

abbrev FV (hm : R0.Legal m) (D : Specs n A X) (t : Forest X E P L) :=
  FP (Glue.triple (Glue.small hm)) (incidence D t) ⊕
    FL (V:=Glue.Line Empty (Fin 3) (R0.Ln m)) (incidence D t)

def size [Fintype A] [Fintype X] [Fintype E] [Fintype P] [Fintype L]
    (hm : R0.Legal m) (D : Specs n A X) (t : Forest X E P L) :=
  Fintype.card (FV hm D t)

end Turaudit.Wire
