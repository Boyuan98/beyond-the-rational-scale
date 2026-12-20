module

public import Audit.BaseFrame

/-! Connect a concrete frame to the subcritical fixed-frame lemma. All witnesses for a fixed point triple are counted before representatives are chosen. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Subcritical
open Finset SimpleGraph Rect Cubic CycleGroup Turaudit.Small Filter PowScale
open scoped Classical
variable {W : Type*} [Fintype W] {H : Reln W} {G : SimpleGraph W}
    {x y w A : W} {a j K n R q L p : ℕ} {hn : R0.Legal n}
variable {t u : Record W} {S : Finset (Record W)} {all : Bool} {τ : Slot → Slot}
variable {B : Low.Frame W} {e f : Single W} {Z : ℕ}

omit [Fintype W] in
theorem same_trace (he : trace3 e=trace3 f) : coords e=coords f := by
  obtain ⟨hz,hr⟩ := Prod.mk.inj he
  exact Prod.ext hz (Prod.ext (congrFun hr false) (congrFun hr true))

theorem Data.at_frame (h : Data G H j R)
    (hs : ∀ t ∈ S, ReadyStep hn G H K j true t ∧ light H Z t)
    (B : Low.Frame W) : Raw hn G K (wall j) R Z (atFrame S B) := by
  have hx (e) (he : e ∈ atFrame S B) := (hs _ (in_frame.mp he)).1
  refine ⟨⟨B,fun e he => (hx e he).full⟩,?_,wall_pos j,?_,?_⟩
  · intro w a
    by_cases hv : (w,B a) ∈ band H j
    · refine ⟨_,(band_range hv).1,?_⟩
      rintro e he rfl
      exact (in_menu.mp ((hx e he).used a)).2
    · refine ⟨∅,by simp,?_⟩
      rintro e he rfl
      exact False.elim (hv (in_menu.mp ((hx e he).used a)).1)
  · intro a
    apply le_trans _ (h.left (B a))
    apply card_le_card
    intro x hh
    obtain ⟨e,he,rfl⟩ := occurs.mp hh
    exact (in_nb H).mpr (incident (hx e he).used a).2.2
  · apply Few.of_used
    intro e he
    have hz : (Cubic.fibre (rev H) (coords e)).card ≤ Z := (hs _ (in_frame.mp he)).2
    apply le_trans _ hz
    apply card_le_card_of_injOn Low.Step.w
    · intro f hf
      obtain ⟨hf,ht⟩ := FinCount.mem.mp hf
      rw [← same_trace ht]
      exact (hx f hf).member
    · intro f hf g hg hw
      exact from_coords (same_trace ((FinCount.mem.mp hf).2.trans (FinCount.mem.mp hg).2.symm)) hw

theorem Data.fix (h : Data G H j R)
    (hs : ∀ t ∈ S, ReadyStep hn G H K j true t ∧ light H Z t) (hp : 0<S.card) :
    ∃ L : Finset (Single W), Raw hn G K (wall j) R Z L ∧
      S.card ≤ 2*Fintype.card W^3*L.card ∧
      S.card*(witnesses L).card ≤ 2*(Fintype.card W*(poolCap j R)^3+1)*L.card := by
  obtain ⟨B,_,hu,hb⟩ := balance hp (sum_frames S) (sum_witnesses h (fun _ ht => (hs _ ht).1.used))
  have he : (univ : Finset (Low.Frame W)).card = Fintype.card W^3 := by
    rw [card_univ,Fintype.card_fun,slot_card]
  rw [he] at hu
  exact ⟨_,h.at_frame hs B,hu,hb⟩

end Turaudit.Subcritical
