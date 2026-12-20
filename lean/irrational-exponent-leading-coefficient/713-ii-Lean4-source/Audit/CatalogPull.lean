module

public import Audit.CatalogRename

/-! Pull each oriented model realization back to the original index sets. Assertions and incidences are transported with the same five bijections. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Catalog
open SimpleGraph Finset PG Module Selector
open scoped Classical
variable {A X E P L : Type} {n m : ℕ}
variable {u : Script A X E P L} {M : Model} {C : Set Model}
variable {A' X' E' P' L' : Type} (α : A ≃ A') (ξ : X ≃ X') (ε : E ≃ E') (π : P ≃ P')
    (ζ : L ≃ L')

theorem relabel_needs (x : Dot X E P) (l : Bar E L) (h : needs u x l) :
    needs (relabel α ξ ε π ζ u) (toDot ξ ε π x) (toBar ε ζ l) := by
  cases l with
  | frame d => cases x <;> exact h
  | leaf e b =>
    cases b <;> cases x <;>
      simp [needs,Wire.member,endpoints,toDot,toBar,relabel,relabelTree] at h ⊢
    all_goals simp_all
  | root l =>
    cases x <;> simp [needs] at h
    simp [toDot,toBar,needs,relabel,relabelTree,h]

def pull (d : Diagram M (relabel α ξ ε π ζ u)) : Diagram M u where
  pt := d.pt ∘ toDot ξ ε π
  ln := d.ln ∘ toBar ε ζ
  chart := d.chart
  pi := d.pi.comp (toDot_inj ξ ε π)
  li := d.li.comp (toBar_inj ε ζ)
  inc x l h := d.inc _ _ (relabel_needs α ξ ε π ζ x l h)
  v := d.v
  d := d.d
  a := d.a
  b := d.b
  c := d.c
  check j := by
    simpa only [relabel,Equiv.symm_apply_apply,Function.comp_apply,toDot] using d.check (α j)

theorem back (h : Pass C (relabel α ξ ε π ζ u)) : Pass C u := by
  obtain ⟨M,hM,hd|hd⟩ := h
  · exact ⟨M,hM,.inl ⟨pull _ _ _ _ _ (Classical.choice hd)⟩⟩
  · exact ⟨M,hM,.inr ⟨pull _ _ _ _ _ (Classical.choice hd)⟩⟩

end Turaudit.Catalog
