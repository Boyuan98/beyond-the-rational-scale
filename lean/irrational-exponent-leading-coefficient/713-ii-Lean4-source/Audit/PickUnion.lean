module

public import Audit.PickAt
public import Audit.PickShade

/-! Union over active witness incidences. The chosen centre and witness are recoverable coordinates and no multiplicity is lost in the union. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Pick
open Finset SimpleGraph Cubic Rect Steps High Pairing
open scoped Classical
variable {W : Type*} [Fintype W] {D : Board W W} {G : SimpleGraph W} {A : Finset (W × W)}
    {Γ : Finset (Square W)} {L : W → W → Finset (W × W)}
    {B g q K n : ℕ} {v i : W} {hn : R0.Legal n}
variable {P Z : Type*} [Fintype P] [Fintype Z] {I : P → Z → Prop}

def pool (hn : R0.Legal n) (G : SimpleGraph W) (K : ℕ)
    (L : W → W → Finset (W × W)) (A : Finset (W × W)) :=
  A.biUnion (batch hn G K L)

omit [Fintype W] in
theorem pool_ok {u : Step W} (h : u ∈ pool hn G K L A) : Action L u ∧ Safe hn G K u := by
  obtain ⟨a,_,he⟩ := mem_biUnion.mp h
  exact ⟨(made he).1,(made he).2.1⟩

theorem pool_count (e : Glue.Edge I) (hf : (Glue.final (Glue.triple (Glue.small hn)) I).Free G)
    (h : Menus D Γ L B g A q) (hg : Inside G (tableOf D))
    (hb : Budget D (Glue.avoidSize (Glue.small hn) I) g q) :
    A.card*q^3 ≤ 32*(pool hn G (4*Glue.avoidSize (Glue.small hn) I) L A).card := by
  rw [pool,card_biUnion]
  · rw [mul_sum]
    calc
      _ = ∑ _ ∈ A, q^3 := by simp
      _ ≤ _ := sum_le_sum fun a ha => batch_count e hf h hg hb ha
  · intro a _ c _ hac
    apply Finset.disjoint_left.mpr
    intro u hu hv
    exact hac ((made hu).2.2.symm.trans (made hv).2.2)

theorem disjoint_centre (h : Menus D Γ L B g A q) {u : Step W} (hu : Action L u)
    (a : Option Bool) : segment u a ≠ u.q.v := (h.distinct _ _ _ _ (hu a)).2

omit [Fintype W] in
theorem distinct_segments {u : Step W} (hu : Safe hn G K u) :
    Function.Injective (segment u) := by
  intro a b he
  apply Rich.roles_inj hu.1
  rw [← (lookup_row u a).2,← (lookup_row u b).2,he]

theorem row_triple (h : Menus D Γ L B g A q) {u : Step W} (hu : Action L u)
    (hs : Safe hn G K u) (a b : Option Bool) (hab : a ≠ b) :
    distinct (u.q.v,segment u a,segment u b) :=
  ⟨(disjoint_centre h hu a).symm,(disjoint_centre h hu b).symm,(distinct_segments hs).ne hab⟩

end Turaudit.Pick
