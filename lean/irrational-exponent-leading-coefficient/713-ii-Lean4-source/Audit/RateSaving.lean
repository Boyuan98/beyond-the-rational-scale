module

public import Audit.RateRoot

/-! Strict polynomial savings, with a potentially different gap at each estimate. Addition preserves positivity of the gap. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.PowScale
open Filter Real Topology
open scoped Classical
variable {b : Base} {u v w : ℕ → ℕ} {a c d : ℝ} {j : ℕ}
variable {e f : ℝ}

def Saving (b : Base) (u : ℕ → ℕ) (a : ℝ) := ∃ c : ℝ, c<a ∧ UpperRate b u c

theorem UpperRate.save (h : UpperRate b u a) (hc : a<c) : Saving b u c := ⟨_,hc,h⟩

theorem Saving.sub (h : Saving b u a) (hs : ∀ᶠ i in atTop, v i ≤ u i) : Saving b v a := by
  obtain ⟨_,hc,hu⟩ := h
  exact hu.sub hs |>.save hc

theorem Saving.sum (h : Saving b u a) (k : Saving b v a) : Saving b (fun i => u i+v i) a := by
  obtain ⟨c,hc,hu⟩ := h
  obtain ⟨d,hd,hv⟩ := k
  exact (hu.sum hv (le_max_left c d) (le_max_right c d)).save (max_lt hc hd)

theorem Saving.mul (h : Saving b u a) (k : UpperRate b v c) (he : a+c ≤ e) :
    Saving b (fun i => u i*v i) e := by
  obtain ⟨_,hc,hu⟩ := h
  exact (hu.mul k).save (by linarith)

theorem UpperRate.save_mul (h : UpperRate b u a) (k : Saving b v c) (he : a+c ≤ e) :
    Saving b (fun i => u i*v i) e := by
  obtain ⟨_,hc,hu⟩ := k
  exact (h.mul hu).save (by linarith)

theorem Saving.contra (h : Saving b u a) (hu : LowerRate b u a) : False := by
  obtain ⟨_,hc,hx⟩ := h
  exact (not_le_of_gt hc) (hu.compare hx)

theorem Saving.keep (h : Saving b w a) (hu : LowerRate b u a) (hs : ∀ᶠ i in atTop, u i≤v i+w i) :
    LowerRate b v a := by
  obtain ⟨_,hc,hx⟩ := h
  exact hu.keep hs hx hc

end Turaudit.PowScale
