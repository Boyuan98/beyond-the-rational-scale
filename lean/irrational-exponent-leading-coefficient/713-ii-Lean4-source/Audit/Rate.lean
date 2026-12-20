module

public import Audit.RectBudget

/-! Polynomial orders of nonnegative counts. Upper bounds allow zeros, lower bounds imply eventual positivity. All bounds use one common base. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.PowScale
open Filter Real Topology
open scoped Classical
structure UpperRate (b : Base) (u : ℕ → ℕ) (a : ℝ) : Prop where
  est : AtMost b (fun i => u i) a

structure LowerRate (b : Base) (u : ℕ → ℕ) (a : ℝ) : Prop where
  est : AtLeast b (fun i => u i) a

structure Rate (b : Base) (u : ℕ → ℕ) (a : ℝ) : Prop where
  hi : UpperRate b u a
  lo : LowerRate b u a

variable {b : Base} {u v w : ℕ → ℕ} {a c d : ℝ} {j : ℕ}

theorem UpperRate.relax (h : UpperRate b u a) (hc : a ≤ c) : UpperRate b u c := ⟨h.est.relax hc⟩

theorem LowerRate.relax (h : LowerRate b u a) (hc : c ≤ a) : LowerRate b u c := by
  refine ⟨fun ε he => ?_⟩
  filter_upwards [b.one,h.est ε he] with i hi hx
  exact (rpow_le_rpow_of_exponent_le hi (by linarith)).trans hx

theorem UpperRate.sub (h : UpperRate b u a) (hs : ∀ᶠ i in atTop, v i ≤ u i) :
    UpperRate b v a := by
  refine ⟨nat_bound (fun ε he => ?_)⟩
  filter_upwards [hs,h.est.bound ε he] with i hi hx
  exact (Nat.cast_le.mpr hi).trans hx

theorem LowerRate.sub (h : LowerRate b u a) (hs : ∀ᶠ i in atTop, u i ≤ v i) :
    LowerRate b v a := by
  refine ⟨fun ε he => ?_⟩
  filter_upwards [hs,h.est ε he] with i hi hx
  exact hx.trans (Nat.cast_le.mpr hi)

theorem UpperRate.mul (h : UpperRate b u a) (k : UpperRate b v c) :
    UpperRate b (fun i => u i*v i) (a+c) := by
  constructor
  simpa only [Nat.cast_mul] using h.est.mul k.est

theorem LowerRate.mul (h : LowerRate b u a) (k : LowerRate b v c) :
    LowerRate b (fun i => u i*v i) (a+c) := by
  refine ⟨fun ε he => ?_⟩
  filter_upwards [b.pos,h.est (ε/2) (by linarith),k.est (ε/2) (by linarith)] with i hi hu hv
  rw [Nat.cast_mul,show a+c-ε=a-ε/2+(c-ε/2) by ring,rpow_add hi]
  exact mul_le_mul hu hv (rpow_nonneg hi.le _) (Nat.cast_nonneg _)

theorem Rate.mul (h : Rate b u a) (k : Rate b v c) : Rate b (fun i => u i*v i) (a+c) :=
  ⟨h.hi.mul k.hi,h.lo.mul k.lo⟩

theorem fixedUpper (b : Base) (j : ℕ) : UpperRate b (fun _ => j) 0 :=
  ⟨constant b _ (Nat.cast_nonneg _)⟩

theorem fixedLower (b : Base) (hj : 0<j) : LowerRate b (fun _ => j) 0 := by
  refine ⟨fun ε he => ?_⟩
  filter_upwards [b.one] with i hi
  exact (rpow_le_one_of_one_le_of_nonpos hi (by linarith)).trans (by exact_mod_cast hj)

theorem UpperRate.pow (h : UpperRate b u a) (k : ℕ) :
    UpperRate b (fun i => u i^k) (k*a) := by
  induction k with
  | zero => simpa using fixedUpper b 1
  | succ k ih => simpa only [pow_succ,Nat.cast_succ,add_mul,one_mul] using ih.mul h

theorem LowerRate.pow (h : LowerRate b u a) (k : ℕ) :
    LowerRate b (fun i => u i^k) (k*a) := by
  induction k with
  | zero => simpa using fixedLower b (by decide : 0<1)
  | succ k ih => simpa only [pow_succ,Nat.cast_succ,add_mul,one_mul] using ih.mul h

theorem Rate.pow (h : Rate b u a) (k : ℕ) : Rate b (fun i => u i^k) (k*a) :=
  ⟨h.hi.pow k,h.lo.pow k⟩

theorem UpperRate.bins (h : UpperRate b u a) :
    UpperRate b (fun i => Rect.bins (u i)) 0 := ⟨Rect.bin_limit h.est⟩

theorem LowerRate.pos (h : LowerRate b u a) : ∀ᶠ i in atTop, 0<u i :=
  h.est.pos.mono fun _ hi => Nat.cast_pos.mp hi

theorem UpperRate.lt (h : UpperRate b u a) (k : LowerRate b v c) (hl : a<c) :
    ∀ᶠ i in atTop, u i<v i := (h.est.lt k.est hl).mono fun _ hi => Nat.cast_lt.mp hi

theorem LowerRate.compare (h : LowerRate b u a) (k : UpperRate b u c) : a ≤ c := by
  by_contra! hh
  obtain ⟨i,hi⟩ := (k.lt h hh).exists
  exact (lt_irrefl _) hi

theorem UpperRate.nonneg (h : UpperRate b u a) (hp : ∀ᶠ i in atTop, 0<u i) : 0 ≤ a :=
  ((fixedLower b (by decide : 0<1)).sub hp).compare h

end Turaudit.PowScale
