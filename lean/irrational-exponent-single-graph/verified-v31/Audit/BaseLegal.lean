module

public import Audit.BaseRecord

/-! Read actual adjacency, seven distinct roles, and the blocker in the original graph for each required order. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Subcritical
open Finset SimpleGraph Rect Cubic CycleGroup Turaudit.Small Filter PowScale
open scoped Classical
variable {W : Type*} [Fintype W] {H : Reln W} {G : SimpleGraph W}
    {x y w A : W} {a j K n R q L p : ℕ} {hn : R0.Legal n}
variable {t u : Record W} {S : Finset (Record W)} {all : Bool} {τ : Slot → Slot}

def legal (hn : R0.Legal n) (G : SimpleGraph W) (K : ℕ) (t : Record W) :=
  Playable hn G K t.2 t.1

theorem play_pack (h : Inside G H) {p : Tri ↥(menu H j w)}
    (hp : proper hn G K (Pick.x (menu H j w)) (Pick.y (menu H j w)) p) :
    legal hn G K (pack3 w p) := by
  obtain ⟨hv,hd,hb,hx⟩ := hp
  have ha := incident (actions_pack p)
  refine ⟨fun a => ⟨h.adj _ _ (ha a).2.1,h.adj _ _ (ha a).2.2⟩,?_,_,controlled hv,?_⟩
  · apply Wire.sum_inj
    · have he : Low.point (pack3 w p).1 = Rich.atRole (Pick.rowTriple (Pick.x _) p) := by
        funext k;rcases k with _|(_|_) <;> rfl
      rw [he]
      exact Rich.roles_inj hd
    · rintro (_|a) (_|b) he
      · rfl
      · exact False.elim ((ha b).1 he)
      · exact False.elim ((ha a).1 he.symm)
      · exact congrArg some (Rich.roles_inj hb he)
    · rintro a (_|b)
      · exact h.dual.ne (ha a).2.1 (ha a).2.1
      · exact h.dual.ne (ha a).2.1 (ha b).2.2
  · intro a ht
    obtain ⟨i,hi⟩ := Rich.uses (Pick.rowTriple (Pick.y _) p) a
    exact hx ⟨i,hi ▸ ht⟩

structure ReadyStep (hn : R0.Legal n) (G : SimpleGraph W) (H : Reln W) (K j : ℕ)
    (all : Bool) (t : Record W) : Prop where
  used : actions H j t
  each : ∀ τ ∈ ordersFor all, legal hn G K (changeOrder τ t)

theorem ReadyStep.play (h : ReadyStep hn G H K j all t) : Playable hn G K t.2 t.1 :=
  h.each id (identity all)

theorem ReadyStep.full (h : ReadyStep hn G H K j true t) : Full hn G K t.2 t.1 :=
  fun τ ht => h.each τ (mem_orders.mpr ht)

theorem ReadyStep.records (h : ReadyStep hn G H K j all t) (ha : wall j≤a) :
    t ∈ Rect.records (Glue.small hn) G K (rev H) a := by
  apply in_records.mpr
  constructor
  · exact fun b => (in_links _ _).mpr
      ⟨(band_range (in_menu.mp (h.used b)).1).1.trans ha,incident h.used b⟩
  · obtain ⟨B,hb,_⟩ := h.play.stop
    exact Pairing.not_available.mpr ⟨B,hb⟩

end Turaudit.Subcritical
