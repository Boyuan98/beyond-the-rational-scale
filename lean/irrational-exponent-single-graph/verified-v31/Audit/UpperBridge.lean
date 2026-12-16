module

public import Audit.ToClean

/-! What is still needed from the combinatorial counterexample argument.
There are no hypotheses here about a good pruned graph or the existence
of a copy of H. Mass and ordered failures refer to the same first core. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Core
open SimpleGraph Finset Glue Filter Real
open scoped Classical

variable {U V P L : Type*} [Fintype U] [Fintype V] [Fintype P] [Fintype L]
  (B : Block U V) (I : P → L → Prop) {k : ℕ} {R : Relation}

abbrev threshold := 1000 * Count (triple B) I

/-- Isolates in G are bookkeeping. They contribute no incidences and
are ignored in the lower degree condition. -/
def PairBounds (k : ℕ) : Prop :=
  ∀ᶠ n : ℕ in atTop, ∀ (G : SimpleGraph (Fin n)) (E : ℝ),
    (n:ℝ)^alpha k ≤ E → E/8 ≤ (edges G:ℝ) →
    (final (triple B) I).Free G → G.IsBipartite →
    (∀ x, G.degree x ≤ Cap.cap n (degreePower k)) → minimum (E/(8*n)) G →
    (heavy G (threshold B I):ℝ) < (Real.sqrt n)^(4-delta k) ∧
      160*(failures B G (4*avoidSize B I):ℝ) ≤ E*(E/(8*n))^2

theorem eventually_big (b : ℕ) (ha : 1 < alpha k) :
    ∀ᶠ n : ℕ in atTop, ∀ E : ℝ, (n:ℝ)^alpha k ≤ E → 8*(b:ℝ)<E/(8*n) := by
  have hu := (tendsto_rpow_atTop (sub_pos.mpr ha)).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [eventually_gt_atTop 0,hu.eventually (eventually_gt_atTop (64*(b:ℝ)))]
    with n hn h
  change 64*(b:ℝ)<(n:ℝ)^(alpha k-1) at h
  have h₀ : 0 < (n:ℝ) := by exact_mod_cast hn
  rw [rpow_sub h₀,rpow_one,lt_div_iff₀ h₀] at h
  intro E hE
  rw [lt_div_iff₀ (by positivity)]
  linarith

theorem cleaning_of_pair_bounds (hk : 119 ≤ k) (e : Edge I) (hb : PairBounds B I k) :
    Cleaning (numbered (final (triple B) I)) (numbered (Inc.graph I)) k (threshold B I) := by
  filter_upwards [hb,eventually_big (avoidSize B I) (alpha_bounds hk).1,
      eventually_gt_atTop 0] with n hpair hbig hn
  intro J E hE he hfree hbip hdeg
  let h := E/(8*n)
  have hh : 8*(avoidSize B I:ℝ) < h := hbig E hE
  have hh' : 0 ≤ h := (show 0 ≤ 8*(avoidSize B I:ℝ) by positivity).trans hh.le
  have h₀ : 0 < (n:ℝ) := by exact_mod_cast hn
  have scale : (n:ℝ)*h = E/8 := by unfold h;field_simp
  have scale' : (Fintype.card (Fin n):ℝ)*h = E/8 := by simpa using scale
  obtain ⟨G,hg⟩ := first_exists J hh'
  obtain ⟨hm,hf⟩ := hpair G E hE (first_edges hg hh' scale' he)
    (fun q => free_numbered.mp hfree (q.trans_le hg.sub))
    (Colorable.mono_left hg.sub hbip)
    (fun x => (degree_le_of_le hg.sub).trans (hdeg x)) hg.min
  exact to_clean B e hn he scale hh hfree hbip hdeg hg hm hf

theorem upper_from_pairs (hk : 10^40 < k) (e : Edge I) (hc : (Inc.graph I).Connected)
    (count : Counting k R) (hp : Plane (numbered (Inc.graph I)) k (threshold B I) R)
    (hb : PairBounds B I k) :
    Upper (ex (numbered (final (triple B) I))) (alpha k) :=
  upper_of_inputs hk (shape_numbered (final_shape _ _ hc e)) count hp
    (cleaning_of_pair_bounds B I (by omega) e hb)

end Turaudit.Core
