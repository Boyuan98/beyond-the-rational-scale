module

public import Audit.ZeroKept

/-! An upper bound for the entire single-order batch in terms of surviving records and a single opposite-side excess. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Subcritical
open Finset SimpleGraph Rect Cubic CycleGroup Filter PowScale
open scoped Classical
variable {W : Type*} [Fintype W] {H : Reln W} {G : SimpleGraph W}
    {x y w A : W} {a j K n R q L p : ℕ} {hn : R0.Legal n}
variable {B : ℕ}

def residue (V R B : ℕ) :=
  9*((V*R)*(R*R^3))+3*((V*R^3)*(R^2*(4*B+2)))

theorem zero_discard (h : Data G H j R) (hn : R0.Legal n) (ha : wall j ≤ a) (B : ℕ) :
    (batch hn G H (4*B) j false).card ≤
      (9*(R*R^3))*excess (rev H) a +
        ((kept (Glue.small hn) G (4*B) (rev H) a a).card + residue (Fintype.card W) R B) := by
  have hs : batch hn G H (4*B) j false ⊆ records (Glue.small hn) G (4*B) (rev H) a :=
    fun _ ht => (in_batch h.inside ht).records ha
  have hh := (card_le_card hs).trans (discard (B:=a) (fun x => h.left x) (fun x => h.right x))
  have ho : order (rev (rev H)) ≤ Fintype.card W := card_le_univ _
  have he : edges (rev H) ≤ Fintype.card W*R :=
    (edges_cap _ (fun x => h.right x)).trans (Nat.mul_le_mul_right _ (card_le_univ _))
  unfold residue
  have h₁ := Nat.mul_le_mul_right (R*R^3) he
  have h₂ := Nat.mul_le_mul_right (R^2*(4*B+2)) (Nat.mul_le_mul_right (R^3) ho)
  linarith only [hh,h₁,h₂]

section rates
variable {X : ℕ → Type*} [∀ i, Fintype (X i)] {b : Base}
variable {E Y : ℕ → Type*} [∀ i, Fintype (E i)] [∀ i, Fintype (Y i)] {n m R : ℕ → ℕ}
    {hn : ∀ i, R0.Legal (n i)} {F : ∀ i, E i → Y i → Prop}
    {J : ∀ i, SimpleGraph (X i)}
variable {φ : ℕ → ℕ} {H I : ∀ i, Rect.Reln (X i)} {a d j : ℕ → ℕ} {r s κ : ℝ}
variable {q p U c : ℕ → ℕ} {all : Bool} {t : ℝ}

theorem residue_small (hv : Ambient hn F J b m R) :
    Saving b (fun i => residue (Fintype.card (X i)) (R i) (blockSize hn F i)) 8 := by
  have hr := hv.degrees
  have hx := hv.size
  exact (((fixedUpper b 9).mul ((hx.mul hr).mul (hr.mul (hr.pow 3)))).save (c:=8)
    (by norm_num)).sum (((fixedUpper b 3).mul ((hx.mul (hr.pow 3)).mul
      ((hr.pow 2).mul hv.blocks))).save (by norm_num))

theorem Start.opposite (h : Start b J H j R) (hv : Ambient hn F J b m R)
    (ha : UpperRate b a (1/10)) (hj : ∀ᶠ i in atTop, wall (j i) ≤ a i) :
    LowerRate b (fun i => excess (rev (H i)) (a i)) 4 := by
  have ht : LowerRate b (fun i => (9*(R i*R i^3))*excess (rev (H i)) (a i)) 8 := by
    apply ((h.kept hv ha).sum (residue_small hv)).keep (h.single hv)
    filter_upwards [h.data,hj] with i hi he
    exact zero_discard hi (hn i) he (blockSize hn F i)
  exact ht.div (Eventually.of_forall fun _ => le_rfl)
    ((fixedUpper b 9).mul (hv.degrees.mul (hv.degrees.pow 3))) (by norm_num)
end rates

end Turaudit.Subcritical
