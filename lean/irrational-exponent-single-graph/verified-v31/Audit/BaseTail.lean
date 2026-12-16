module

public import Audit.BaseTriple

/-! A high triple is charged with its witness before counting the at most R cubed choices of bases. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Subcritical
open Finset SimpleGraph Rect Cubic CycleGroup Turaudit.Small Filter PowScale
open scoped Classical
variable {W : Type*} [Fintype W] {H : Reln W} {G : SimpleGraph W}
    {x y w A : W} {a j K n R q L p : ℕ} {hn : R0.Legal n}
variable {t u : Record W} {S : Finset (Record W)} {all : Bool} {τ : Slot → Slot}

theorem discarded (h : Data G H j R) (hs : ∀ u ∈ S, ReadyStep hn G H K j all u) (Z : ℕ) :
    (S.filter fun u => ¬light H Z u).card*(Z+1)^2 ≤ third (rev H)*R^3 := by
  let T := S.filter fun u => ¬light H Z u
  have he : T.card ≤ (Pick.high (rev H) Z).card*R^3 := by
    apply FinCount.upper (f:=fun t : Record W => (coords t.1,t.1.w))
    · intro t ht
      obtain ⟨ht,hl⟩ := mem_filter.mp ht
      exact Pairing.mem_choices.mpr ⟨mem_filter.mpr ⟨mem_univ _,lt_of_not_ge hl⟩,(hs _ ht).member⟩
    rintro ⟨p,i⟩ _
    apply le_trans _ (h.complete p)
    apply card_le_card_of_injOn baseTri
    · intro t hh
      obtain ⟨ht,hx⟩ := FinCount.mem.mp hh
      obtain ⟨hy,_⟩ := Prod.mk.inj hx
      rw [← hy]
      exact (hs _ (mem_filter.mp ht).1).at_bases
    · intro t ht u hu hx
      obtain ⟨hc,hw⟩ := Prod.mk.inj ((FinCount.mem.mp ht).2.trans (FinCount.mem.mp hu).2.symm)
      exact Prod.ext (from_coords hc hw) (base_ext hx)
  apply (Nat.mul_le_mul_right _ he).trans
  rw [mul_right_comm]
  exact Nat.mul_le_mul_right _ (Pick.high_bound _ _)

section rates
variable {X : ℕ → Type*} [∀ i, Fintype (X i)] {b : Base}
variable {E Y : ℕ → Type*} [∀ i, Fintype (E i)] [∀ i, Fintype (Y i)] {n m R : ℕ → ℕ}
    {hn : ∀ i, R0.Legal (n i)} {F : ∀ i, E i → Y i → Prop}
    {J : ∀ i, SimpleGraph (X i)}
variable {φ : ℕ → ℕ} {H I : ∀ i, Rect.Reln (X i)} {a d j : ℕ → ℕ} {r s κ : ℝ}
variable {q p U c : ℕ → ℕ} {t : ℝ}

theorem Start.third (h : Start b J H j R) (hv : Ambient hn F J b m R) :
    UpperRate b (fun i => Cubic.third (rev (H i))) 5 := by
  have hp : ∀ᶠ i in atTop, Inside (J i) (tableOf (board (rev (H i)) 0 0)) := by
    filter_upwards [h.data] with i hi
    rw [underlying]
    exact hi.inside.dual
  simpa only [underlying] using Pick.third_upper (hv.physical hp)

theorem Start.trim (h : Start b J H j R) (hv : Ambient hn F J b m R)
    (hc : LowerRate b (fun i => (moves hn F J H j all i).card) 8) :
    ∃ Z, UpperRate b Z 0 ∧
      LowerRate b (fun i => ((moves hn F J H j all i).filter (light (H i) (Z i))).card) 8 := by
  let T := moves hn F J H j all
  let loss := fun i Z => ((T i).filter fun u => ¬light (H i) Z u).card
  have hm := (h.third hv).mul (hv.degrees.pow 3)
  have hl : ∀ᶠ i in atTop, ∀ Z, loss i Z*(Z+1)^2 ≤ Cubic.third (rev (H i))*R i^3 := by
    filter_upwards [h.data] with i hi
    exact discarded hi (fun _ ht => in_batch hi.inside (show _ ∈ T i from ht))
  obtain ⟨Z,hz,he⟩ := PowScale.trim (loss:=loss) (c:=0) hc (hm.relax (by norm_num)) hl
  refine ⟨Z,hz,hc.charge (j:=2) ?_⟩
  filter_upwards [he] with i hi
  have hh := card_filter_add_card_filter_not (s:=T i) (light (H i) (Z i))
  change 2*((T i).filter fun u => ¬light (H i) (Z i) u).card < (T i).card at hi
  change (T i).card ≤ 2*((T i).filter (light (H i) (Z i))).card
  omega

end rates

end Turaudit.Subcritical
