module

public import Audit.WeightedSW
public import Audit.Reduction

/-! Two evaluations of the weighted bound imply a prime in the
required interval, uniformly in the modulus. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Analytic
open Finset Real Filter

theorem extract {q : ℕ} {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y)
    (hgt : thetaAP q 1 x < thetaAP q 1 y) :
    ∃ p : ℕ, p.Prime ∧ p ≡ 1 [MOD q] ∧ x < (p:ℝ) ∧ (p:ℝ) ≤ y := by
  by_contra! hn
  apply hgt.ne
  unfold thetaAP
  apply sum_congr _ (fun _ _ => rfl)
  ext p
  simp only [mem_filter,mem_Ioc,Nat.le_floor_iff hx.le,Nat.le_floor_iff (hx.le.trans hxy)]
  constructor
  · rintro ⟨⟨hp,hh⟩,ha⟩
    exact ⟨⟨hp,hh.trans hxy⟩,ha⟩
  · rintro ⟨⟨hp,hh⟩,ha,hb⟩
    exact ⟨⟨hp,le_of_not_gt (fun h => (hn p ha hb h).not_ge hh)⟩,ha,hb⟩

theorem positive_gap {L u x y : ℝ} (hu : 0 < u) (hu1 : u ≤ 1)
    (h₁ : |x - exp (L-u)| ≤ exp (L-u)*(u/4))
    (h₂ : |y - exp L| ≤ exp L*(u/4)) : x < y := by
  calc
    _ ≤ exp (L-u)*(1+u/4) := by linarith [(abs_le.mp h₁).2]
    _ < exp (L-u)*((1+u)*(1-u/4)) :=
      mul_lt_mul_of_pos_left (by nlinarith) (exp_pos _)
    _ ≤ exp (L-u)*(exp u*(1-u/4)) := by
      have hu' : 1+u ≤ exp u := by simpa only [add_comm] using add_one_le_exp u
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right hu' (by linarith)) (exp_pos _).le
    _ = exp L*(1-u/4) := by rw [← mul_assoc,← exp_add,sub_add_cancel]
    _ ≤ _ := by linarith [(abs_le.mp h₂).1]

theorem prime_short (h : PrimeError) : ShortWindow := by
  obtain ⟨A,hA⟩ := eventually_atTop.mp h
  filter_upwards [eventually_ge_atTop (8:ℝ),eventually_ge_atTop (A+1)] with L hL hL'
  intro q hq hqL
  let u := 1/L^2
  have hp : 0 < L := by linarith
  have hu : 0 < u := by unfold u;positivity
  have hu1 : u ≤ 1 := by
    unfold u
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  have haux : ∀ t : ℝ, L-1 ≤ t →
      |(q.totient:ℝ)*thetaAP q 1 (exp t)-exp t| ≤ exp t*(u/4) := by
    intro t ht
    have htl : L/2 ≤ t := by linarith
    have ht2 : L^2 ≤ 4*t^2 := by nlinarith
    have ht3 : L^2 ≤ t^3 := by
      nlinarith [mul_le_mul_of_nonneg_right (show 4 ≤ t by linarith) (sq_nonneg t)]
    apply (hA t (by linarith) q hq (hqL.trans ht3)).trans
    apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
    have htp : 0 < t := by linarith
    unfold u
    field_simp
    linarith
  have hgap := positive_gap hu hu1 (haux (L-u) (by linarith)) (haux L (by linarith))
  have hpos : 0 < (q.totient:ℝ) := by exact_mod_cast Nat.totient_pos.mpr hq
  have hgt := lt_of_mul_lt_mul_left hgap hpos.le
  obtain ⟨p,hp',hc,hlo,hhi⟩ := extract (exp_pos _) (exp_le_exp.mpr (by linarith)) hgt
  refine ⟨p,hp',hc,?_,hhi⟩
  apply lt_of_le_of_lt _ hlo
  rw [sub_eq_add_neg L,exp_add]
  exact mul_le_mul_of_nonneg_left
    (by simpa only [sub_eq_add_neg,add_comm] using add_one_le_exp (-u)) (exp_pos _).le

theorem original (h : SW3) : ShortWindow := prime_short (simplify h)

theorem uniform (h : SW3) (k : ℕ) : UniformWindow k :=
  uniform_of_short k (original h)

theorem transfer
    (h : ∀ᶠ k : ℕ in atTop, k.Prime → k ≡ 1 [MOD 117] →
      ∃ (M : GraphClass) (R : Relation) (m l : ℕ) (F : SimpleGraph (Fin m))
        (H : SimpleGraph (Fin l)), Inputs k M R F H)
    (hsw : SW3) : PaperGoal :=
  conditional_paper h (fun k _ => uniform hsw k)

end Turaudit.Analytic
