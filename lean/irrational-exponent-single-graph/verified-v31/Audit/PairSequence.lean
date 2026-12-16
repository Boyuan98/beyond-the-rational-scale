module

public import Audit.Powers
public import Audit.PairLabels
public import Audit.Large

/-! Quantifiers at the cusp. The count on the right of the small-set moment
bound is uniform over all subsets, even ones chosen after looking at the pairs.
It is enough to retain a fixed proportion at every fixed threshold. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Pairing
open Finset Filter Real Topology PowScale
open scoped Classical
variable {X I : ℕ → Type*} [∀ n, Fintype (X n)]
    (b : Base) (D : ∀ n, Board (X n) (I n)) (T : ∀ n, Finset (Edge (X n) (I n)))

def uniformMoment := Boundary.MomentInput (J:=fun n => Finset (I n)) b.N
  (fun _ V => V.card)
  (fun n V => ∑ x : X n, (((V.filter fun j => j ∈ (D n).N x).card:ℝ))^2)

theorem use_moment (hm : uniformMoment b D)
    (hp : AtMost b (fun n => (D n).p) (1/3)) (hd : AtMost b (fun n => (D n).d) (1/3)) :
    ∃ z : ℝ, 0 < z ∧ z < 1/3 ∧ ∀ᶠ n in atTop, Moment (D n) (b.N n^(2-z)) := by
  obtain ⟨ω,hw,_,hs⟩ := (hp.mul hd).slow
  obtain ⟨t,ht,h⟩ := hm ω hw
  refine ⟨min (t/2) (1/4),lt_min (by linarith) (by norm_num),
    (min_le_right _ _).trans_lt (by norm_num),?_⟩
  filter_upwards [hs,h,b.one] with n hs' h' h1
  intro V hv
  have hv' : (V.card:ℝ) ≤ (D n).p*((D n).d:ℝ) := by exact_mod_cast hv
  rw [show (1:ℝ)/3+1/3=2/3 from by norm_num] at hs'
  apply le_trans (h' V (hv'.trans hs'))
  exact rpow_le_rpow_of_exponent_le h1 (by linarith [min_le_left (t/2) (1/4)])

omit [∀ n, Fintype (X n)] in
def limited (n : ℕ) (H : ℕ) := (T n).filter (Truncated (D n) H)

omit [∀ n, Fintype (X n)] in
def keepAt (f : ℝ) := ∀ᶠ n in atTop,
  3*(T n).card ≤ 4*(limited D T n ⌊b.N n^f⌋₊).card

omit [∀ n, Fintype (X n)] in
theorem diagonal_limit (hf : ∀ f : ℝ, 0 < f → f < 1/3 → keepAt b D T f) :
    ∃ H : ℕ → ℕ, AtMost b (fun n => H n) 0 ∧
      ∀ᶠ n in atTop, 3*(T n).card ≤ 4*(limited D T n (H n)).card := by
  obtain ⟨ω,hw,_,hs⟩ := Boundary.slow (fun n f =>
    3*(T n).card ≤ 4*(limited D T n ⌊b.N n^f⌋₊).card) hf
  refine ⟨fun n => ⌊b.N n^(ω n)⌋₊,nat_bound ?_,hs⟩
  intro ε hε
  filter_upwards [(tendsto_order.mp hw).2 ε hε,b.one] with n he h1
  apply le_trans (Nat.floor_le (rpow_nonneg ((show (0:ℝ) ≤ 1 by norm_num).trans h1) _))
  exact rpow_le_rpow_of_exponent_le h1 (by linarith)

omit [∀ n, Fintype (X n)] in
theorem fixed_limit (f : ℝ) : AtMost b (fun n => (⌊b.N n^f⌋₊:ℝ)) f := by
  apply nat_bound
  intro ε hε
  filter_upwards [b.one] with n h1
  exact (Nat.floor_le (rpow_nonneg (zero_le_one.trans h1) _)).trans
    (rpow_le_rpow_of_exponent_le h1 (by linarith))

structure CriticalData : Prop where
  x : AtMost b (fun n => Fintype.card (X n)) 2
  u : AtMost b (fun n => (D n).u) 1
  d : AtMost b (fun n => (D n).d) (1/3)
  p : AtMost b (fun n => (D n).p) (1/3)
  pairs : AtLeast b (fun n => (T n).card) 8
  legal : ∀ᶠ n in atTop, ∀ e ∈ T n, Legal (D n) e
  rich : ∀ f : ℝ, 0 < f → f < 1/3 → keepAt b D T f
  moment : uniformMoment b D

theorem del_scale (h : CriticalData b D T)
    {H : ℕ → ℕ} (cut : AtMost b (fun n => H n) 0) (z : ℝ) :
    AtMost b (fun n => 16*deletion (D n) (H n) (b.N n^(2-z)) (b.N n^(1/3-z/2))) (8-z/2) := by
  have ht := (cut.sq.mul (power b (2-z))).div_power (1/3-z/2)
  have hl := (h.d.mul h.p).mul (h.u.mul h.p.sq)
  have hu := (constant b 16 (by norm_num)).mul (((h.x.mul h.u.sq).mul ht).mul hl)
  exact hu.relax (by linarith)

end Turaudit.Pairing
