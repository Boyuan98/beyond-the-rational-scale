module

public import Audit.WeightedSW
public import Audit.AuxCover

/-! Alternative external input. Fiori–Kadiri–Swidinsky, arXiv:2206.12557,
Corollary 14 (28), rewritten with t = sqrt (log x / R).
This file does not prove that external analytic estimate. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Aux
open Real Filter SimpleGraph

def Rf : ℝ := 5.5666305

def FKS28 : Prop :=
  ∀ x : ℝ, 2 ≤ x → let t := √(log x / Rf)
    |Chebyshev.theta x - x| ≤ x * (121.0961 * t^3 * exp (-(2*t)))

theorem theta (x : ℝ) : thetaAP 1 1 x = Chebyshev.theta x := by
  simp only [thetaAP,Chebyshev.theta,Nat.modEq_one,and_true]

theorem ordinary_of_FKS (hf : FKS28) : OrdinaryPNT := by
  have hr : 0 < Rf := by unfold Rf;norm_num
  refine ⟨1/√Rf,by positivity,?_⟩
  have ht : Tendsto (fun L : ℝ => √(L/Rf)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp (tendsto_id.atTop_div_const hr)
  filter_upwards [tendsto_exp_atTop.eventually (eventually_ge_atTop (2:ℝ)),
    ht.eventually (Analytic.decay_linear 121.0961 (by norm_num : (0:ℝ) < 1) 3),
    eventually_ge_atTop (0:ℝ)] with L hx hL hpos
  have hh := hf _ hx
  rw [log_exp] at hh
  rw [theta]
  apply hh.trans
  apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
  let t := √(L/Rf)
  have ht' : 1/√Rf*√L = t := by unfold t;rw [Real.sqrt_div hpos];ring
  rw [ht']
  change 121.0961 * t^3 * exp (-(2*t)) ≤ exp (-t)
  change 121.0961 * (t^3 * exp (-(1*t))) ≤ 1 at hL
  rw [one_mul] at hL
  rw [show -(2*t)= -t+-t by ring,exp_add]
  convert mul_le_mul_of_nonneg_right hL (exp_pos (-t)).le using 1 <;> ring

structure ExtendedInputs (k : ℕ) (M : GraphClass) (R : Relation)
    {m l : ℕ} (F : SimpleGraph (Fin m)) (H : SimpleGraph (Fin l)) : Prop where
  shape : Shape F
  models : ∃ J p₀ : ℕ, ∃ c : ℝ, 0 < J ∧ 0 < c ∧ ExtendedSupply M k J p₀ c
  count : Counting k R
  exclude : ∀ v G, M v G → H.Free G
  plane : Plane H k (1000*m) R
  force : ∀ v G, M v G → F ⊑ G → H ⊑ G
  clean : Cleaning F H k (1000*m)

theorem from_ordinary
    (h : ∀ᶠ k : ℕ in atTop, k.Prime → k ≡ 1 [MOD 117] →
      ∃ (M : GraphClass) (R : Relation) (m l : ℕ) (F : SimpleGraph (Fin m))
        (H : SimpleGraph (Fin l)), ExtendedInputs k M R F H)
    (hθ : OrdinaryPNT) : PaperGoal := by
  obtain ⟨K,hK⟩ := eventually_atTop.mp h
  refine ⟨max K (10^40),?_⟩
  intro k hk hp hr
  obtain ⟨M,R,m,l,F,H,hi⟩ := hK k ((le_max_left _ _).trans hk.le) hp hr
  obtain ⟨J,p₀,c,hJ,hc,hs⟩ := hi.models
  have hb := (le_max_right _ _).trans_lt hk
  exact ⟨m,F,hi.shape,sharp hb hJ hc hi.shape hs hi.count hi.exclude hi.plane
    hi.force hi.clean hθ⟩

end Turaudit.Aux
