module

public import Audit.SmallFreq

/-! The absence of two incoming arrows contradicts the aggregate no-walk bound. All coincidences are charged before invoking the walk. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Small
open Finset SimpleGraph Pairing Filter PowScale Real Topology
open scoped Classical
variable {X : ℕ → Type*} [∀ i, Fintype (X i)] {b : Base}
    {L : ∀ i, Finset (Single (X i))} {D R g m : ℕ → ℕ} {r t : ℝ}
    {S P : Slot → ℕ → ℕ} {h d : Slot → ℝ} {τ : Slot → Slot}

def sideFee (L : ∀ i, Finset (Single (X i))) (P : Slot → ℕ → ℕ) (F D : ℕ → ℕ) (a : Bool) :=
  fun i => debitAt (locations (L i) (row a)).card (P (some (!a)) i)
    (locations (L i) (joint a)).card (F i) (D i)

theorem Frequencies.side (f : Frequencies b L D R g m r t S P h d)
    (a : Bool) (hh : 1/2<h (some a)-d (some (!a))) :
    Saving b (sideFee L P (S none) D a) (t+h none) := by
  unfold sideFee
  rw [show (fun i => debitAt (locations (L i) (row a)).card (P (some (!a)) i)
      (locations (L i) (joint a)).card (S none i) (D i)) =
    (fun i => debitAt (locations (L i) (axis (some a))).card (P (some (!a)) i)
      (locations (L i) (omitAt (some (!a)))).card (S none i) (D i)) from by
        funext i;rw [joint_as];rfl]
  exact side_rate f.pos f.cut f.large (f.high _) (f.lower _) (f.lower _) hh
    (f.points _) (f.two _) (f.pairs _) (f.one _) f.choices

theorem Frequencies.arrow (f : Frequencies b L D R g m r t S P h d) :
    h (some false)-d (some true) ≤ 1/2 ∨ h (some true)-d (some false) ≤ 1/2 := by
  by_contra! hn
  have ha := f.side false hn.1
  have hb := f.side true hn.2
  have hw := (f.count.hi.mul (f.choices.pow 2)).save (c:=t+h none)
    (by push_cast;linarith only [f.cut,f.large,f.lower none])
  have hg := f.slow.sum (fixedUpper b 3) (d:=0) le_rfl le_rfl
  have ht := hg.save_mul ((ha.sum hb).sum hw) (e:=t+h none) (by linarith)
  have hx := (f.points none).save_mul ht (e:=(2:ℕ)*t) (by push_cast;linarith)
  apply hx.contra ((f.count.lo.pow 2).sub ?_)
  filter_upwards [f.physical,f.sizes] with i hp hi
  exact light hp.1 (hi none).2.1 (X:=fun a => (locations (L i) (row a)).card)
    (V:=fun a => P (some (!a)) i) (Y:=fun a => (locations (L i) (joint a)).card)
    (fun _ => le_rfl) (fun a => by rw [joint_as];exact (hi _).2.2)
    (fun _ => le_rfl) hp.2.1.shut hp.2.2

end Turaudit.Small
