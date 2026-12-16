module

public import Audit.PickGood

/-! Read the incidence distribution directly from the oriented four-cycle menus. The witness degree as well as the opposite degree must lie in the same cap. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Pick
open Finset SimpleGraph Cubic Rect Steps High Pairing
open scoped Classical
variable {W : Type*} [Fintype W] {D : Board W W} {G : SimpleGraph W} {A : Finset (W × W)}
    {Γ : Finset (Square W)} {L : W → W → Finset (W × W)}
    {B g q K n : ℕ} {v i : W} {hn : R0.Legal n}

structure Menus (D : Board W W) (Γ : Finset (Square W)) (L : W → W → Finset (W × W))
    (B g : ℕ) (A : Finset (W × W)) (q : ℕ) : Prop where
  table : Cyclic D Γ L B g
  many : ∀ v i, (v,i) ∈ A → q ≤ (L v i).card
  rows : ∀ v i, (v,i) ∈ A → (localRows D v i).card ≤ g
  distinct : ∀ v i c z, (c,z) ∈ L v i → c≠i ∧ z≠v

def x (S : Finset (W × W)) (a : ↥S) := a.val.2
def y (S : Finset (W × W)) (a : ↥S) := a.val.1

theorem fraction (h : Menus D Γ L B g A q) (hi : (v,i) ∈ A) :
    (univ.image (x (L v i))).card ≤ g := by
  apply le_trans _ (h.rows _ _ hi)
  apply card_le_card
  intro z hz
  obtain ⟨⟨⟨c,z⟩,hc⟩,_,rfl⟩ := mem_image.mp hz
  exact mem_filter.mpr ⟨h.table.chosen _ _ _ _ hc,(on_short _ (h.table.line _ _ _ _ hc)).1⟩

theorem distribution (h : Menus D Γ L B g A q) (hi : (v,i) ∈ A)
    (hg : Inside G (tableOf D)) (hq : 2*D.u≤q) :
    Glue.Incidences G (x (L v i)) (y (L v i)) (D.d+D.p) := by
  let S := L v i
  have hu : (univ.image (y S)).card ≤ D.u := by
    apply le_trans _ (D.width v)
    apply card_le_card
    intro c hc
    obtain ⟨⟨⟨c,z⟩,he⟩,_,rfl⟩ := mem_image.mp hc
    exact h.table.point _ _ _ _ he
  refine ⟨?_,?_,?_,?_,?_⟩
  · rintro ⟨⟨c,z⟩,he⟩
    exact hg.adj z c (on_short D (h.table.line _ _ _ _ he)).2.1
  · rintro ⟨⟨a,b⟩,_⟩ ⟨⟨a',b'⟩,_⟩ he
    exact Subtype.ext (Prod.ext (Prod.mk.inj he).2 (Prod.mk.inj he).1)
  · intro z
    by_cases hz : z ∈ D.sel v
    · apply le_trans _ ((D.width_sel _ _ hz).trans (Nat.le_add_right _ _))
      apply card_le_card_of_injOn (y S)
      · rintro ⟨⟨c,b⟩,hc⟩ hh
        have he : b=z := (mem_filter.mp hh).2
        subst b
        exact mem_inter.mpr ⟨h.table.point _ _ _ _ hc,
          (on_short _ (h.table.line _ _ _ _ hc)).2.1⟩
      · intro a ha b hb he
        exact Subtype.ext (Prod.ext he ((mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm))
    · apply le_trans _ (Nat.zero_le _)
      rw [Nat.le_zero,card_eq_zero]
      apply eq_empty_iff_forall_notMem.mpr
      rintro ⟨⟨c,b⟩,hc⟩ hh
      have he : b=z := (mem_filter.mp hh).2
      exact hz (he ▸ h.table.chosen _ _ _ _ hc)
  · intro c
    apply le_trans _ ((short_le D i c).trans (Nat.le_add_left _ _))
    apply card_le_card_of_injOn (x S)
    · rintro ⟨⟨a,z⟩,ha⟩ hh
      have he : a=c := (mem_filter.mp hh).2
      subst a
      exact h.table.line _ _ _ _ ha
    · intro a ha b hb he
      exact Subtype.ext (Prod.ext ((mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm) he)
  · rw [Fintype.card_coe]
    exact (Nat.mul_le_mul_left 2 hu).trans (hq.trans (h.many _ _ hi))

end Turaudit.Pick
