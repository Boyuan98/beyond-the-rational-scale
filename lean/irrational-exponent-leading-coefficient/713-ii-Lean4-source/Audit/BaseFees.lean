module

public import Audit.BaseLarge
public import Audit.CycleRace

/-! Strict inequalities used to pay for simultaneous unavailability. All constants are uniform in the chosen witness. -/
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

theorem menu_fee (hr : UpperRate b R 1) (hc : UpperRate b c 0) :
    UpperRate b (fun i => Pick.fee (R i) (R i) (4*c i)) 1 :=
  ((fixedUpper b 2).mul hr).sum (hr.mul ((fixedUpper b 4).mul hc)) (by norm_num) (by norm_num)

theorem pool_rate (hr : UpperRate b R 1) (hj : LowerRate b (wall ∘ j) r) :
    UpperRate b (fun i => poolCap (j i) (R i)) (2-r) :=
  ((fixedUpper b 2).mul (hr.pow 2)).div (Eventually.of_forall fun i => cap_product _ _)
    hj (by push_cast;linarith)

theorem drc_fee (hr : UpperRate b R 1) (hc : UpperRate b c 0)
    (hp : UpperRate b p (2-r)) (hu : UpperRate b U (1-r/2)) (hr' : r<1/3) :
    UpperRate b (fun i => Pairs.fee (c i) (R i) (U i) (p i) (R i) (R i^2)) (10-r) := by
  have hx := (hc.mul hu).sum ((fixedUpper b 2).mul hp) (d:=2-r) (by linarith) (by linarith)
  have hy := ((hr.pow 2).pow 3).mul hx
  have hz := ((hr.pow 3).mul ((((fixedUpper b 2).mul hc).mul hr).pow 3)).mul hu
  exact ((hr.pow 2).mul (hy.sum hz (d:=8-r) (by push_cast;linarith)
    (by push_cast;linarith))).relax (by push_cast;linarith)

theorem first_check (hr : UpperRate b R 1) (hc : UpperRate b c 0) (hq : LowerRate b q 2)
    (p : ℕ → ℕ) : ∀ᶠ i in atTop, Check false (R i) (c i) (p i) (q i) := by
  filter_upwards [(((fixedUpper b 8).mul hc).mul hr).lt hq (by norm_num),
    ((fixedUpper b 96).mul (menu_fee hr hc)).lt hq (by norm_num)] with i hh hk
  exact ⟨hh,hk.le⟩

theorem all_check (hr : UpperRate b R 1) (hc : UpperRate b c 0) (hq : LowerRate b q 2)
    (hp : UpperRate b p (2-r)) (hr₀ : 0<r) (hr' : r<1/3) :
    ∀ᶠ i in atTop, Check true (R i) (c i) (p i) (q i) := by
  obtain ⟨U,hu⟩ := Small.rate_above b (show 0≤1-r/2 by linarith)
  have hf := fixedUpper b factor
  have hs := (hf.mul (hr.mul hu.hi)).lt hq (by linarith)
  have hh := ((fixedUpper b 2).mul hc).lt hu.lo (by linarith)
  have ht := (((hf.mul (hr.pow 3)).pow 3).mul (drc_fee hr hc hp hu.hi hr')).lt
    ((hq.pow 9).mul hu.lo) (by push_cast;linarith)
  have hd := (hf.mul ((fixedUpper b 3).mul (menu_fee hr hc))).lt hq (by norm_num)
  filter_upwards [hu.lo.pos,hh,hs,ht,hd] with i hi h₀ h₁ h₂ h₃
  exact ⟨U i,hi,h₀.le,h₁.le,h₂.le,h₃.le⟩

end Turaudit.Subcritical
