module

public import Exact.Scale
public import Audit.FailureFromMass

/-! The failure estimate at arbitrary positive constant density. The original threshold E ≥ n^α is replaced by the exact hypothesis used after the scale comparison. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Exact
open Real Filter SimpleGraph LossPower
open scoped Classical

set_option exponentiation.threshold 50000
namespace Trim
variable {k n a : ℕ} {u : ℝ}

theorem from_mass (hk : 10^40 < k) (ha : R0.Legal a) (hl : a+1=2*k) (K T : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ (G : SimpleGraph (Fin n)) (E : ℝ), (Real.sqrt n)^(3-eta k) ≤ E →
      (∀ w, G.degree w ≤ Cap.cap n (degreePower k)) → Core.minimum (E/(8*n)) G →
      (heavy G T:ℝ) ≤ (Real.sqrt n)^(4-delta k) →
      160*(Core.failures (Glue.small ha) G K:ℝ) ≤ E*(E/(8*n))^2 := by
  filter_upwards [eventually_room hk K T] with n s
  intro G E hE hdeg hmin hmass
  let N := Real.sqrt n
  let D := Cap.cap n (degreePower k)
  let q := qsize N (eta k)
  have hn : (n:ℝ) = N^2 := (Real.sq_sqrt (Nat.cast_nonneg _)).symm
  have hE' : N^(3-eta k) ≤ E := hE
  obtain ⟨hD,hd⟩ := cap_range s.toScale hn
  obtain ⟨hq,hq'⟩ := q_range s.toScale hE' hn
  have hK : K+5 ≤ q := by
    have hk' := s.block.trans ((rpow_le_rpow_of_exponent_le s.one.le
      (show eta k ≤ 1-2*eta k by linarith [s.tiny])).trans hq)
    exact_mod_cast hk'
  have hr := one_le_rpow s.one.le (show 0 ≤ (1:ℝ)/4 by norm_num)
  have hw := ready s.toScale hd (by omega : 40 ≤ (k-1)+1) s.length
  obtain ⟨R,P,C,hf,hP,hC,hR⟩ := Low.estimate ha T
    (show Core.minimum ((3*q:ℕ):ℝ) G from fun w h => hq'.trans (hmin w h))
    hK (show a+1=2*((k-1)+1) by omega) hD hr hdeg hw
  rw [Fintype.card_fin] at hR hP
  rw (occs := .pos [1]) [hn] at hR
  have hP' : (P:ℝ) ≤ N^(4-delta k)+N^2*D := by
    have h₁ : (P:ℝ) ≤ (heavy G T:ℝ) + (n:ℝ)*D := by exact_mod_cast hP
    rw [hn] at h₁
    exact h₁.trans (add_le_add hmass le_rfl)
  have hb := combine s.toScale (Nat.cast_nonneg D) hd hq hP' (Nat.cast_nonneg C)
    (by exact_mod_cast hC : (C:ℝ)*q ≤ P) (R:=R) (hR.trans (cap_bound s.toScale hd s.colour))
  have h₁ : N^(1-2*eta k) ≤ E/(8*n) :=
    hq.trans ((Nat.cast_le.mpr (show q ≤ 3*q by omega)).trans hq')
  apply le_trans _ (hb.trans (expense s.toScale hE' h₁))
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast hf) (by norm_num)

theorem cover (hk : 10^40 < k) (hu : 0<u) :
    ∀ᶠ n : ℕ in atTop, (Real.sqrt n)^(3-eta k) ≤ 8*n*(u*degree k n) := by
  filter_upwards [eventually_gt_atTop 0,min_degree hk hu] with n hn he
  have hr := Real.sqrt_pos.mpr (by positivity : (0:ℝ)<n)
  have hw := mul_le_mul_of_nonneg_left he (Nat.cast_nonneg n)
  have hl : (n:ℝ)*(n:ℝ)^minPower k=(Real.sqrt n)^(3-eta k) := by
    conv_lhs => rw [← Real.sq_sqrt (Nat.cast_nonneg (α:=ℝ) n)]
    rw [LossPower.root_pow hr.le,← Real.rpow_two,← Real.rpow_add hr]
    unfold minPower
    ring_nf
  rw [hl] at hw
  linarith [Real.rpow_nonneg (Real.sqrt_nonneg (n:ℝ)) (3-eta k)]

end Trim
end Turaudit.Exact
