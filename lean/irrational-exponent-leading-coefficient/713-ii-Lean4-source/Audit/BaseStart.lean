module

public import Audit.BaseFees

/-! Lower exponent eight for the actual records, including witnesses and all three bases. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Subcritical
open Finset SimpleGraph Rect Cubic CycleGroup Filter PowScale
open scoped Classical
variable {X : ℕ → Type*} [∀ i, Fintype (X i)] {b : Base}
variable {E Y : ℕ → Type*} [∀ i, Fintype (E i)] [∀ i, Fintype (Y i)] {n m R : ℕ → ℕ}
    {hn : ∀ i, R0.Legal (n i)} {F : ∀ i, E i → Y i → Prop}
    {J : ∀ i, SimpleGraph (X i)}
variable {φ : ℕ → ℕ} {H I : ∀ i, Rect.Reln (X i)} {a d j : ℕ → ℕ} {r s κ : ℝ}
variable {q p U c : ℕ → ℕ} {all : Bool} {t : ℝ}

def moves (hn : ∀ i, R0.Legal (n i)) (F : ∀ i, E i → Y i → Prop) (J : ∀ i, SimpleGraph (X i))
    (H : ∀ i, Reln (X i)) (j : ℕ → ℕ) (all : Bool) :=
  fun i => batch (hn i) (J i) (H i) (4*blockSize hn F i) (j i) all

theorem block_rate (hv : Ambient hn F J b m R) : UpperRate b (blockSize hn F) 0 := by
  apply hv.blocks.sub
  filter_upwards with i
  omega

structure Start (b : Base) (J : ∀ i, SimpleGraph (X i)) (H : ∀ i, Reln (X i))
    (j R : ℕ → ℕ) : Prop where
  data : ∀ᶠ i in atTop, Data (J i) (H i) (j i) (R i)
  mass : LowerRate b (CycleGroup.mass H j) 4

theorem Start.bar (h : Start b J H j R) (hv : Ambient hn F J b m R) :
    LowerRate b (fun i => Subcritical.bar (H i) (j i)) 2 := by
  have hw := ((fixedUpper b 2).mul hv.size).sum (fixedUpper b 1) (d:=2) (by norm_num) (by norm_num)
  have ht : LowerRate b (fun i => Subcritical.bar (H i) (j i)+1) 2 :=
    h.mass.div (Eventually.of_forall fun _ => bar_bound _ _) hw (by norm_num)
  exact ht.keep (Eventually.of_forall fun _ => le_rfl) (fixedUpper b 1) (by norm_num)

theorem Start.hosts (h : Start b J H j R) (hv : Ambient hn F J b m R) :
    LowerRate b (fun i => (Subcritical.hosts (H i) (j i)).card) 2 :=
  h.mass.div (h.data.mono fun _ hi => hi.hosts)
    ((fixedUpper b 2).mul (hv.degrees.pow 2)) (by norm_num)

theorem Start.count (h : Start b J H j R) (hv : Ambient hn F J b m R)
    (hc : ∀ᶠ i in atTop, Check all (R i) (blockSize hn F i) (poolCap (j i) (R i))
      (Subcritical.bar (H i) (j i))) :
    LowerRate b (fun i => (moves hn F J H j all i).card) 8 := by
  have ht := ((h.hosts hv).mul ((h.bar hv).pow 3)).relax (by norm_num : (8:ℝ) ≤ 2+(3:ℕ)*2)
  apply ht.charge (j:=32)
  filter_upwards [h.data,hv.valid,hc] with i hi he hc'
  exact hi.groupCount he.1.some he.2.2.1 hc'

theorem Start.positive (h : Start b J H j R) (hv : Ambient hn F J b m R)
    (hj : LowerRate b (wall ∘ j) r) (hr : 0<r) (hr' : r<1/3) :
    LowerRate b (fun i => (moves hn F J H j true i).card) 8 :=
  h.count hv (all_check hv.degrees (block_rate hv) (h.bar hv) (pool_rate hv.degrees hj) hr hr')

theorem Start.single (h : Start b J H j R) (hv : Ambient hn F J b m R) :
    LowerRate b (fun i => (moves hn F J H j false i).card) 8 :=
  h.count hv (first_check hv.degrees (block_rate hv) (h.bar hv) _)

end Turaudit.Subcritical
