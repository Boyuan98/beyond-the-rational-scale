module

public import Audit.FixedWalk

/-! The full failure-budget conclusion of §11.7 from the stated mass
bound for a fixed parameter and arbitrary fixed blocking budget. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.LossPower
open Real Filter SimpleGraph
open scoped Classical
variable {N E : ℝ} {k n a : ℕ}

structure Room (N : ℝ) (k K T : ℕ) : Prop extends Scale N (eta k) (delta k) where
  block : ((K+5:ℕ):ℝ) ≤ N^(eta k)
  colour : colourCost K T ≤ N^(eta k)
  length : lengthCost (k-1) ≤ N^(eta k)

theorem eventually_room (hk : 10^40 < k) (K T : ℕ) :
    ∀ᶠ n : ℕ in atTop, Room (Real.sqrt n) k K T := by
  obtain ⟨he,ht,hd,hu⟩ := eta_delta hk
  have hx := Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  have hy := (tendsto_rpow_atTop he).comp hx
  filter_upwards [hx.eventually (eventually_gt_atTop 1),hy.eventually (eventually_ge_atTop 2080),
    hy.eventually (eventually_ge_atTop ((K+5:ℕ):ℝ)),
    hy.eventually (eventually_ge_atTop (colourCost K T)),
    hy.eventually (eventually_ge_atTop (lengthCost (k-1)))]
    with n hn h₀ h₁ h₂ h₃
  exact ⟨⟨hn,he,ht,hd,hu,h₀⟩,h₁,h₂,h₃⟩

theorem from_mass (hk : 10^40 < k) (ha : R0.Legal a) (hl : a+1=2*k) (K T : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ (G : SimpleGraph (Fin n)) (E : ℝ), (n:ℝ)^alpha k ≤ E →
      (∀ w, G.degree w ≤ Cap.cap n (degreePower k)) → Core.minimum (E/(8*n)) G →
      (heavy G T:ℝ) ≤ (Real.sqrt n)^(4-delta k) →
      160*(Core.failures (Glue.small ha) G K:ℝ) ≤ E*(E/(8*n))^2 := by
  filter_upwards [eventually_room hk K T] with n s
  intro G E hE hdeg hmin hmass
  let N := Real.sqrt n
  let D := Cap.cap n (degreePower k)
  let q := qsize N (eta k)
  have hn : (n:ℝ) = N^2 := (Real.sq_sqrt (Nat.cast_nonneg _)).symm
  have hE' := size_lower hk s.one hn hE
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

end Turaudit.LossPower
