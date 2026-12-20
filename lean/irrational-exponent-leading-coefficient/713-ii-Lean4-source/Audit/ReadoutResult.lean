module

public import Audit.ReadoutPowers

/-! Arithmetic recovery, including all transfers from local consistency. The realizing models are allowed to vary and need only satisfy the displayed order and row laws. No hypotheses about recovered eigenspaces, trace identities or the characteristic remain. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Readout
open Finset Local Module
open scoped Classical
variable {L : Type} [Field L] {k b n : ℕ} {σ : L ≃+* L} {g z x y u v : L}
variable {t : Table L}
variable (hc : Accepts k t b) (hb : 1000≤b)
open PlaneField
variable [Fintype L]

include hc in
theorem recover (hk : 0<k) (hs : required k≤b)
    (hsize : (Fintype.card L:ℝ)^(9/10:ℝ) ≤ t.S.card) :
    Fintype.card (Spectrum t.σ)=finrank (fix t.σ) L ∧
    (t.S.card:ℝ) ≤ (Fintype.card L:ℝ)^(1-xi k) := by
  have hb := floor_budget hs
  obtain ⟨d,hd,hd',ht,he⟩ := target_power hc hb
  obtain ⟨c,hc'⟩ := z_power hc hb
  choose z hz hz' using list_spaces hc hb
  exact Trace.after_tests (F:=↥(fix t.σ)) (p:=ringChar L) (σ:=over_fix t.σ)
    (g:=list hc hb) (z:=z) (Z:=t.h.z) (c:=c)
    hk hd hd' (over_fix_base t.σ) (regular hc hb) (size_dvd t.σ)
    (list_inj hc hb) (list_ne hc hb) hz hz' (prime_bound hc hs) (pell_base hc hb hs he)
    (separated hc hb) hsize (z_out hc hb) hc' (row_test hc hb) (list_missing hc hb hd' ht)

theorem arithmetic (hk : 0<k) (t : Table L) (h : Accepts k t (required k))
    (hs : (Fintype.card L:ℝ)^(9/10:ℝ) ≤ t.S.card) :
    (t.S.card:ℝ) ≤ (Fintype.card L:ℝ)^(1-xi k) :=
  (recover h hk (le_refl _) hs).2

end Turaudit.Readout
