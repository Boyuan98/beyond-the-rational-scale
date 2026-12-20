module

public import Audit.LossPowers
public import Mathlib.Analysis.SpecialFunctions.Log.Base

/-! Power bounds at one finite scale. No extraction of an implicit subsequence or suppression of constants. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Rect
open Real
open scoped Classical
structure Scale where
  N : ℝ
  ε : ℝ
  one : 1 < N
  ep : 0 < ε
  tiny : ε ≤ 1/10^9
  large : 100 ≤ N^ε

structure Up (s : Scale) (x : ℕ) (a : ℝ) : Prop where
  val : (x:ℝ) ≤ s.N^a

structure Down (s : Scale) (x : ℕ) (a : ℝ) : Prop where
  val : s.N^a ≤ (x:ℝ)

structure Exact (s : Scale) (x : ℕ) (a : ℝ) : Prop where
  hi : Up s x a
  lo : Down s x a

variable {s : Scale} {x y z i : ℕ} {a b c : ℝ}
theorem Scale.pos (s : Scale) : 0 < s.N := zero_lt_one.trans s.one
theorem Scale.cost (s : Scale) {x : ℕ} (h : x ≤ 100) : Up s x s.ε :=
  ⟨le_trans (by exact_mod_cast h : (x:ℝ) ≤ 100) s.large⟩

theorem Up.relax (ha : Up s x a) (h : a ≤ b) : Up s x b :=
  ⟨ha.val.trans (rpow_le_rpow_of_exponent_le s.one.le h)⟩

theorem Down.relax (ha : Down s x a) (h : b ≤ a) : Down s x b :=
  ⟨(rpow_le_rpow_of_exponent_le s.one.le h).trans ha.val⟩

theorem Up.sub (ha : Up s x a) (h : y ≤ x) : Up s y a :=
  ⟨(Nat.cast_le.mpr h).trans ha.val⟩

theorem Down.sub (ha : Down s x a) (h : x ≤ y) : Down s y a :=
  ⟨ha.val.trans (Nat.cast_le.mpr h)⟩

theorem Down.compare (ha : Down s x a) (hb : Up s x b) : a ≤ b :=
  (rpow_le_rpow_left_iff s.one).mp (ha.val.trans hb.val)

theorem Down.pos (ha : Down s x a) : 0 < x :=
  Nat.cast_pos.mp ((rpow_pos_of_pos s.pos _).trans_le ha.val)

theorem Up.nonneg (ha : Up s x a) (h : 0 < x) : 0 ≤ a :=
  Down.compare (a:=0) ⟨by rw [rpow_zero]; exact_mod_cast h⟩ ha

theorem Up.mul (ha : Up s x a) (hb : Up s y b) : Up s (x*y) (a+b) := by
  constructor
  rw [Nat.cast_mul]
  exact LossPower.prod s.one (Nat.cast_nonneg _) ha.val hb.val le_rfl

theorem Down.mul (ha : Down s x a) (hb : Down s y b) : Down s (x*y) (a+b) := by
  constructor
  rw [Nat.cast_mul,rpow_add s.pos]
  exact mul_le_mul ha.val hb.val (rpow_nonneg s.pos.le _) (Nat.cast_nonneg _)

theorem Up.pow (ha : Up s x a) (i : ℕ) : Up s (x^i) (a*i) := by
  constructor
  rw [Nat.cast_pow,rpow_mul_natCast s.pos.le]
  exact pow_le_pow_left₀ (Nat.cast_nonneg x) ha.val _

theorem Down.pow (ha : Down s x a) (i : ℕ) : Down s (x^i) (a*i) := by
  constructor
  rw [Nat.cast_pow,rpow_mul_natCast s.pos.le]
  exact pow_le_pow_left₀ (rpow_nonneg s.pos.le _) ha.val _

theorem Up.add (ha : Up s x a) (hb : Up s y b) (h : a ≤ c) (k : b ≤ c) :
    Up s (x+y) (c+s.ε) := by
  constructor
  rw [Nat.cast_add,rpow_add s.pos]
  apply (add_le_add (ha.relax h).val (hb.relax k).val).trans
  rw [← mul_two]
  exact mul_le_mul_of_nonneg_left (le_trans (by norm_num : (2:ℝ) ≤ 100) s.large)
    (rpow_nonneg s.pos.le _)

theorem Up.sum (ha : Up s x a) (hb : Up s y b) (h : a+s.ε ≤ c) (k : b+s.ε ≤ c) :
    Up s (x+y) c := by
  exact (ha.add hb (c:=c-s.ε) (by linarith) (by linarith)).relax (by linarith)

theorem Down.div (ha : Down s z a) (h : z ≤ x*y) (hb : Up s x b) (k : b+c ≤ a) :
    Down s y c := by
  constructor
  apply (mul_le_mul_iff_right₀ (rpow_pos_of_pos s.pos b)).mp
  rw [← rpow_add s.pos]
  apply (rpow_le_rpow_of_exponent_le s.one.le k).trans
  apply (ha.sub h).val.trans
  rw [Nat.cast_mul]
  exact mul_le_mul_of_nonneg_right hb.val (Nat.cast_nonneg _)

theorem Up.div (ha : Up s z a) (h : x*y ≤ z) (hb : Down s x b) (k : a ≤ b+c) :
    Up s y c := by
  have hu := (ha.sub h).val
  rw [Nat.cast_mul,mul_comm] at hu
  exact ⟨LossPower.cancel s.one (Nat.cast_nonneg _) hu hb.val (by linarith)⟩

theorem Down.keep (ha : Down s z a) (h : z ≤ x+y) (hb : Up s y b)
    (k : b+s.ε < a) (l : c+s.ε < a) : Down s x c := by
  by_contra hf
  have ht : Up s x c := ⟨(lt_of_not_ge (fun hl => hf ⟨hl⟩)).le⟩
  have hu := (ha.sub h).compare (ht.add hb (le_max_left _ _) (le_max_right _ _))
  rcases le_total b c with hl|hl
  · rw [max_eq_left hl] at hu; linarith
  · rw [max_eq_right hl] at hu; linarith

theorem Scale.exponent (s : Scale) {x : ℕ} (hx : 0 < x) : ∃ a, Exact s x a := by
  have he := rpow_logb s.pos s.one.ne' (show 0 < (x:ℝ) by exact_mod_cast hx)
  exact ⟨_,⟨he.ge⟩,⟨he.le⟩⟩

theorem Scale.cut (s : Scale) (a : ℝ) (ha : s.ε ≤ a) :
    Up s ⌊s.N^a⌋₊ a ∧ Down s ⌊s.N^a⌋₊ (a-s.ε) := by
  have ht : 1 ≤ s.N^(a-s.ε) := one_le_rpow s.one.le (by linarith)
  have hu := mul_le_mul_of_nonneg_right s.large (rpow_nonneg s.pos.le (a-s.ε))
  rw [← rpow_add s.pos,add_sub_cancel] at hu
  exact ⟨⟨Nat.floor_le (rpow_nonneg s.pos.le _)⟩,⟨by linarith [Nat.lt_floor_add_one (s.N^a)]⟩⟩

theorem Up.square (ha : Up s (x^2) a) (h : a ≤ 2*b) : Up s x b := by
  have hu := (ha.relax h).val
  rw [Nat.cast_pow,mul_comm,rpow_mul s.pos.le,rpow_two] at hu
  exact ⟨le_of_sq_le_sq hu (rpow_nonneg s.pos.le _)⟩

theorem Down.false_of (ha : Down s x a) (hb : Up s x b) (h : b < a) : False :=
  h.not_ge (ha.compare hb)

theorem Scale.alternative (s : Scale) (x : ℕ) (a : ℝ) : Down s x a ∨ Up s x a :=
  (le_total (s.N^a) (x:ℝ)).imp Down.mk Up.mk

end Turaudit.Rect
