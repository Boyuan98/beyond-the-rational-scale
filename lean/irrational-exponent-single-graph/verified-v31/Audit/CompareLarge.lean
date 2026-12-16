module

public import Audit.CompareRatio

/-! Extract a large set V of good rows for a single reference c. Every associated domain is contained in B and has at least w/(16Λ) available inputs. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Compare
open Finset Catalog
open scoped Classical
open Transport
variable {U Z I : Type} {f : Labels U Z} {b : Bool} {p q : U × U} {x y : U}
    {S : Finset (Atom U)} {n m k : ℕ} {w : World U} {P Q R : World U → Prop}
variable {o : U} {B : Finset U} {j : ℕ} {Λ : ℝ}
variable {V : Finset U} {c d : U}
variable [Fintype U] [Fintype Z]

theorem Base.pos (h : Scale f Λ) (hb : Base f Λ o B) : 0<(B.card:ℝ) :=
  (half_pos h.pos).trans_le hb.large

theorem Scale.ratio_mass (h : Scale f Λ) (hb : Base f Λ o B) :
    ∃ c∈B, 2*size U*small U Λ ≤ ((Pairing.choices B (domain f B c)).card:ℝ) := by
  obtain ⟨c,hc,hd⟩ := best h.proper (show B.Nonempty by
    apply card_pos.mp;exact_mod_cast hb.pos h)
  let d := ((Pairing.choices B (domain f B c)).card:ℝ)
  have he : (B.card:ℝ)^4 ≤ size Z*((B.card:ℝ)*d) := by unfold size d;exact_mod_cast hd
  have ht : (B.card:ℝ)^3 ≤ Λ*size U*d := by
    apply (mul_le_mul_iff_right₀ (hb.pos h)).mp
    calc
      _ = (B.card:ℝ)^4 := by ring
      _ ≤ _ := he
      _ ≤ _ := (mul_le_mul_of_nonneg_right h.count
        (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))).trans_eq (by ring)
  have hu := (pow_le_pow_left₀ (half_pos h.pos).le hb.large 3).trans ht
  have hl := h.positive
  have hw := h.pos
  refine ⟨c,hc,?_⟩
  apply (mul_le_mul_iff_right₀ (mul_pos hl hw)).mp
  change _ ≤ Λ*size U*d
  unfold small
  exact le_trans (le_of_eq (by field_simp;ring)) hu

def rich (f : Labels U Z) (Λ : ℝ) (B : Finset U) (c : U) :=
  B.filter fun x => small U Λ ≤ ((domain f B c x).card:ℝ)

omit [Fintype Z] in
theorem rich_iff : x∈rich f Λ B c ↔ x∈B ∧ small U Λ ≤ ((domain f B c x).card:ℝ) :=
  on_filter

theorem tail (h : Scale f Λ) (B : Finset U) (c : U) :
    ((Pairing.choices B (domain f B c)).card:ℝ) ≤
      size U*small U Λ+((rich f Λ B c).card:ℝ)*size U := by
  let D := domain f B c
  let V := rich f Λ B c
  have hs : Pairing.choices B D ⊆ Pairing.choices (B \ V) D ∪ Pairing.choices V D := by
    rintro ⟨x,y⟩ hz
    obtain ⟨hx,hy⟩ := Pairing.mem_choices.mp hz
    by_cases hv : x∈V
    · exact mem_union_right _ (Pairing.mem_choices.mpr ⟨hv,hy⟩)
    exact mem_union_left _ (Pairing.mem_choices.mpr ⟨mem_sdiff.mpr ⟨hx,hv⟩,hy⟩)
  have ht := Nat.cast_le (α:=ℝ) |>.mpr ((card_le_card hs).trans (card_union_le _ _))
  rw [Nat.cast_add] at ht
  apply ht.trans
  apply add_le_add
  · apply le_trans _ (mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr (card_le_univ (B \ V))) h.small_pos.le)
    apply choice_le
    intro x hx
    obtain ⟨hx,hn⟩ := mem_sdiff.mp hx
    exact le_of_not_ge fun hh => hn (rich_iff.mpr ⟨hx,hh⟩)
  · exact choice_le (fun x _ => Nat.cast_le.mpr (card_le_univ _))

end Turaudit.Compare
