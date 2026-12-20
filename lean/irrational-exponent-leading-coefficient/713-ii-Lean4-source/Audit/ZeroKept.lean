module

public import Audit.BasePositive

/-! At zero exponent a fixed small positive cutoff on both sides gives a strict power saving after removing the exceptional records. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Subcritical
open Finset SimpleGraph Rect Cubic CycleGroup Filter PowScale
open scoped Classical
variable {W : Type*} [Fintype W] {H : Reln W} {G : SimpleGraph W}
    {x y w A : W} {a j K n R q L p : ℕ} {hn : R0.Legal n}
variable {s : Rect.Scale} {m c B : ℕ}

theorem kept_small (h : Data G H j R)
    (hl : n+1=2*(m+1)) (hb : Rect.Budget s (Fintype.card W) B c m)
    (hx : Up s (Fintype.card W) (201/100)) (hr : Up s R (101/100))
    (ha : Up s a (11/100)) (hp : 1≤R) (hn : R0.Legal n) :
    Up s (kept (Glue.small hn) G (4*B) (rev H) a a).card (39/5) := by
  have hw := hb.walk.relax (LossPower.raise s.one (Nat.cast_nonneg _) hr.val 2 (by norm_num))
  have ht := kept_bound (A:=a) (K:=4*B) (hn:=hn) h.inside.dual
    (fun x => h.left x) le_rfl hp hl (Real.one_le_rpow s.one.le (by linarith [s.ep])) hw
  have hi := ((hx.sub (show order (rev (rev H)) ≤ _ from card_le_univ _)).pow 6).val
  rw [Nat.cast_pow] at hi
  have he := bill_upper hr ha ha hb.colour (by norm_num)
  have hn' : 0 ≤ Low.bill R a a (4*B) (s.N^(2*s.ε)) := by
    have := s.pos
    unfold Low.bill
    positivity
  apply Up.square (a:=78/5) _ (by norm_num)
  constructor
  rw [Nat.cast_pow]
  exact ht.trans (LossPower.prod s.one hn' hi he (by push_cast;linarith only [s.tiny]))

section rates
variable {X : ℕ → Type*} [∀ i, Fintype (X i)] {b : Base}
variable {E Y : ℕ → Type*} [∀ i, Fintype (E i)] [∀ i, Fintype (Y i)] {n m R : ℕ → ℕ}
    {hn : ∀ i, R0.Legal (n i)} {F : ∀ i, E i → Y i → Prop}
    {J : ∀ i, SimpleGraph (X i)}
variable {φ : ℕ → ℕ} {H I : ∀ i, Rect.Reln (X i)} {a d j : ℕ → ℕ} {r s κ : ℝ}
variable {q p U c : ℕ → ℕ} {all : Bool} {t : ℝ}

def survivors (hn : ∀ i, R0.Legal (n i)) (F : ∀ i, E i → Y i → Prop) (J : ∀ i, SimpleGraph (X i))
    (H : ∀ i, Reln (X i)) (a : ℕ → ℕ) :=
  fun i => (kept (Glue.small (hn i)) (J i) (4*blockSize hn F i) (rev (H i)) (a i) (a i)).card

theorem Start.kept (h : Start b J H j R) (hv : Ambient hn F J b m R)
    (ha : UpperRate b a (1/10)) : Saving b (survivors hn F J H a) 8 := by
  have he := budgets hv.len hv.size.est hv.blocks.est hv.colours hv.constants.est
  refine ⟨39/5,by norm_num,⟨nat_bound fun ε hε => ?_⟩⟩
  filter_upwards [h.data,h.mass.pos,hv.valid,he,hv.size.est.strict (c:=201/100) (by norm_num),
    hv.degrees.est.strict (c:=101/100) (by norm_num),ha.est.strict (c:=11/100) (by norm_num)]
    with i hi hp hh hs hx hr hu
  obtain ⟨s,hs,_,hb⟩ := hs
  rw [← hs] at hx hr hu ⊢
  have hp' : 1≤R i := by
    have hm := hi.hosts
    change 0 < weight (H i) (j i) at hp
    by_contra! hn'
    simp [Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hn')] at hm
    omega
  exact ((kept_small hi hh.2.1 hb ⟨hx⟩ ⟨hr⟩ (a:=a i) ⟨hu⟩ hp' (hn i)).relax
    (le_add_of_nonneg_right hε.le)).val
end rates

end Turaudit.Subcritical
