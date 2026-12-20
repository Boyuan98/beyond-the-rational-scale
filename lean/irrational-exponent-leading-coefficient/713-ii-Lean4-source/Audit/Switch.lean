module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Finset.Union
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Rat.Defs
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-! Algebra and quantifiers of the one-graph encoding in §§8–9.
No claim that the hypotheses are supplied by a particular incidence graph. -/
@[expose] public section
set_option autoImplicit false
namespace Turaudit.Switch
open Finset
variable {K : Type*} [Field K]

/-- Two copies of the same affine operation on coordinate sums. -/
def EdgeEq (m c : K) (p q : K × K) : Prop :=
  p.2 + q.2 = m * (p.1 + q.1) + c

/-- Length 2n+1. The construction in the draft takes n = 499. -/
def OddPath (m c : K) : ℕ → K × K → K × K → Prop
  | 0, p, q => EdgeEq m c p q
  | n+1, p, q => ∃ r t, EdgeEq m c p r ∧ EdgeEq m c r t ∧ OddPath m c n t q

theorem odd_transport {m c : K} {n : ℕ} {p q : K × K}
    (h : OddPath m c n p q) : EdgeEq m c p q := by
  induction n generalizing p with
  | zero => exact h
  | succ n ih =>
    obtain ⟨r,t,h1,h2,h3⟩ := h
    have h4 := ih h3
    unfold EdgeEq at h1 h2 h4 ⊢
    linear_combination h1 - h2 + h4

theorem nonzero_input {m : K} {n : ℕ} {p q : K × K}
    (h : OddPath m 0 n p q) (hout : p.2 + q.2 ≠ 0) : p.1 + q.1 ≠ 0 := by
  have he := odd_transport h
  intro hzero
  apply hout
  rw [show p.2+q.2 = m*(p.1+q.1)+0 from he,hzero,mul_zero,add_zero]

theorem compare_differences {x y r s z z' : K}
    (hx : z-x = z'-r) (hy : z-y = z'-s) : y-x = s-r := by
  linear_combination hx - hy

theorem compare_ratios {x y r s z z' : K}
    (hx : z/x = z'/r) (hy : z/y = z'/s)
    (x0 : x ≠ 0) (y0 : y ≠ 0) (r0 : r ≠ 0) (s0 : s ≠ 0) (z0 : z ≠ 0) :
    y/x = s/r := by
  rw [div_eq_div_iff x0 r0] at hx ⊢
  rw [div_eq_div_iff y0 s0] at hy
  apply mul_left_cancel₀ z0
  linear_combination y * hx - x * hy

/-- Six comparisons in a single switch. In particular no cancellation at
zero is used for the implicit positions. -/
structure Gate (h s s' x y : K) where
  p : K
  p' : K
  r : K
  r' : K
  b : K
  b' : K
  p0 : p ≠ 0
  p'0 : p' ≠ 0
  r0 : r ≠ 0
  r'0 : r' ≠ 0
  b0 : b ≠ 0
  dp : p-x = s-h
  dp' : p'-x = s'-h
  dr : r-y = s-h
  dr' : r'-y = s'-h
  qr : b/r = b'/r'
  qp : b/p = b'/p'

theorem gate_product {h s s' x y : K} (g : Gate h s s' x y) :
    (s'-s)*(x-y) = 0 := by
  have h1 := (div_eq_div_iff g.r0 g.r'0).mp g.qr
  have h2 := (div_eq_div_iff g.p0 g.p'0).mp g.qp
  have h3 : g.p*g.r' - g.p'*g.r = 0 := by
    apply mul_left_cancel₀ g.b0
    linear_combination g.p * h1 - g.r * h2
  have p : g.p = x + s - h := by linear_combination g.dp
  have p' : g.p' = x + s' - h := by linear_combination g.dp'
  have r : g.r = y + s - h := by linear_combination g.dr
  have r' : g.r' = y + s' - h := by linear_combination g.dr'
  rw [p,p',r,r'] at h3
  linear_combination h3

/-- One adjacent jump forces all occurrences in the same test at once.
The two terminal values must come from distinct explicit vertices. -/
theorem one_active {n : ℕ} (s : ℕ → K) {h : K} (headTail : s 0 ≠ s n)
    (Args : ℕ → Type*) (var val : ∀ i, Args i → K)
    (gs : ∀ i, i < n → ∀ a : Args i, Gate h (s i) (s (i+1)) (var i a) (val i a)) :
    ∃ i, i < n ∧ s i ≠ s (i+1) ∧ ∀ a : Args i, var i a = val i a := by
  have hj : ∃ i, i < n ∧ s i ≠ s (i+1) := by
    by_contra! hc
    have hind : ∀ i, i ≤ n → s 0 = s i := by
      intro i
      induction i with
      | zero => intro; rfl
      | succ i ih => intro hi; exact (ih (by omega)).trans (hc i hi)
    exact headTail (hind n le_rfl)
  obtain ⟨i,hi,hd⟩ := hj
  refine ⟨i,hi,hd,?_⟩
  intro a
  exact sub_eq_zero.mp ((mul_eq_zero.mp (gate_product (gs i hi a))).resolve_left
    (sub_ne_zero.mpr hd.symm))

/-- The four forbidden sets need not be independent. -/
theorem inactive_value {α : Type*} (W : Finset α) (bad : Fin 4 → Finset α) (S : ℕ)
    (hW : 4 * S < 100 * W.card) (hbad : ∀ i, 100 * (bad i).card ≤ S) :
    ∃ y ∈ W, ∀ i, y ∉ bad i := by
  classical
  have hsum : 100 * ∑ i, (bad i).card ≤ 4 * S := by
    rw [Finset.mul_sum]
    simpa using (Finset.sum_le_sum (s := univ) (fun i _ => hbad i))
  have hcard : (univ.biUnion bad).card < W.card := by
    have h := Finset.card_biUnion_le (s := univ) (t := bad)
    omega
  by_contra! hn
  apply hcard.not_ge
  apply card_le_card
  intro y hy
  obtain ⟨i,hi⟩ := hn y hy
  exact mem_biUnion.mpr ⟨i,mem_univ _,hi⟩

/-- Negative check. Dropping the test b ≠ 0 would allow a false assertion
even with all four denominators nonzero. -/
theorem zero_output_counterexample :
    let h : ℚ := 1
    let s : ℚ := 2
    let s' : ℚ := 3
    let x : ℚ := 4
    let y : ℚ := 5
    let p := x + s - h
    let p' := x + s' - h
    let r := y + s - h
    let r' := y + s' - h
    s ≠ s' ∧ x ≠ y ∧ p ≠ 0 ∧ p' ≠ 0 ∧ r ≠ 0 ∧ r' ≠ 0 ∧
      0 / p = 0 / p' ∧ 0 / r = 0 / r' := by norm_num

end Turaudit.Switch
