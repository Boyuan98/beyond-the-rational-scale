module

public import Audit.Diagonal

/-! One-sided polynomial scales along a single sequence. These do
not presuppose existence of logarithms of vanishing counts. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.PowScale
open Filter Real Topology

structure Base where
  N : ℕ → ℝ
  large : Tendsto N atTop atTop

structure AtMost (b : Base) (u : ℕ → ℝ) (a : ℝ) : Prop where
  nonneg : ∀ᶠ n in atTop, 0 ≤ u n
  bound : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, u n ≤ b.N n ^ (a+ε)

def AtLeast (b : Base) (u : ℕ → ℝ) (a : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, b.N n ^ (a-ε) ≤ u n

variable {b : Base} {u v : ℕ → ℝ} {a c : ℝ}

theorem Base.one (b : Base) : ∀ᶠ n in atTop, 1 ≤ b.N n :=
  b.large.eventually (eventually_ge_atTop 1)

theorem Base.pos (b : Base) : ∀ᶠ n in atTop, 0 < b.N n :=
  b.large.eventually (eventually_gt_atTop 0)

theorem Base.dominates (b : Base) {a : ℝ} (ha : 0 < a) (r : ℝ) :
    ∀ᶠ n in atTop, r < b.N n^a :=
  ((tendsto_rpow_atTop ha).comp b.large).eventually (eventually_gt_atTop r)

theorem nat_bound {f : ℕ → ℕ} (h : ∀ ε : ℝ, 0 < ε →
    ∀ᶠ n in atTop, (f n:ℝ) ≤ b.N n^(a+ε)) : AtMost b (fun n => f n) a :=
  ⟨Eventually.of_forall fun _ => Nat.cast_nonneg _,h⟩

theorem constant (b : Base) (r : ℝ) (hr : 0 ≤ r) : AtMost b (fun _ => r) 0 := by
  refine ⟨Eventually.of_forall (fun _ => hr),?_⟩
  intro ε hε
  simpa only [zero_add] using (b.dominates hε r).mono (fun _ h => h.le)

theorem power (b : Base) (a : ℝ) : AtMost b (fun n => b.N n^a) a := by
  refine ⟨b.pos.mono (fun _ h => rpow_nonneg h.le _),?_⟩
  intro ε hε
  exact b.one.mono fun _ h => rpow_le_rpow_of_exponent_le h (by linarith)

theorem AtMost.mul (x : AtMost b u a) (y : AtMost b v c) :
    AtMost b (fun i => u i * v i) (a+c) := by
  refine ⟨(x.nonneg.and y.nonneg).mono (fun _ h => mul_nonneg h.1 h.2),?_⟩
  intro ε hε
  filter_upwards [x.bound (ε/2) (by linarith),y.bound (ε/2) (by linarith),
    y.nonneg,b.pos] with i hu hv h₀ hN
  apply le_trans (mul_le_mul hu hv h₀ (rpow_nonneg hN.le _))
  rw [← rpow_add hN,show a+ε/2+(c+ε/2)=a+c+ε from by ring]

theorem AtMost.sq (x : AtMost b u a) : AtMost b (fun i => u i ^ 2) (2*a) := by
  simpa only [pow_two,two_mul] using x.mul x

theorem AtMost.div_power (x : AtMost b u a) (c : ℝ) :
    AtMost b (fun i => u i / b.N i ^ c) (a-c) := by
  refine ⟨(x.nonneg.and b.pos).mono (fun _ h => div_nonneg h.1 (rpow_nonneg h.2.le _)),?_⟩
  intro ε hε
  filter_upwards [x.bound ε hε,b.pos] with i hu hN
  rw [show a-c+ε=a+ε-c from by ring, rpow_sub hN]
  exact div_le_div_of_nonneg_right hu (rpow_nonneg hN.le _)

theorem AtMost.relax (x : AtMost b u a) (h : a ≤ c) : AtMost b u c := by
  refine ⟨x.nonneg,?_⟩
  intro ε hε
  exact ((x.bound ε hε).and b.one).mono fun i h' =>
    h'.1.trans (rpow_le_rpow_of_exponent_le h'.2 (by linarith))

theorem AtMost.lt (x : AtMost b u a) (y : AtLeast b v c) (h : a < c) :
    ∀ᶠ n in atTop, u n < v n := by
  filter_upwards [x.bound ((c-a)/3) (by linarith),y ((c-a)/3) (by linarith),
    b.large.eventually (eventually_gt_atTop 1)] with i hu hv h1
  exact (hu.trans_lt (rpow_lt_rpow_of_exponent_lt h1 (by linarith))).trans_le hv

theorem AtMost.strict (x : AtMost b u a) (h : a < c) :
    ∀ᶠ n in atTop, u n ≤ b.N n ^ c := by
  simpa only [add_sub_cancel] using x.bound (c-a) (by linarith)

theorem AtLeast.pos (x : AtLeast b u a) : ∀ᶠ i in atTop, 0 < u i :=
  ((x 1 one_pos).and b.pos).mono fun _ h => (rpow_pos_of_pos h.2 _).trans_le h.1

theorem AtMost.slow (x : AtMost b u a) :
    ∃ ω : ℕ → ℝ, Tendsto ω atTop (𝓝 0) ∧ (∀ n, 0 < ω n) ∧
       ∀ᶠ n in atTop, u n ≤ b.N n ^ (a+ω n) :=
  Boundary.slow (fun n f => u n ≤ b.N n ^ (a+f)) (fun f hf _ => x.bound f hf)

end Turaudit.PowScale
