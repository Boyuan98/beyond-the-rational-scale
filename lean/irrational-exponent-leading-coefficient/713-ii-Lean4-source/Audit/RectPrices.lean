module

public import Audit.RectTable

/-! Track the terms for a fixed witness and for the deleted coincidences separately, before taking any square roots. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Rect
open Finset SimpleGraph
open scoped Classical
variable {s : Scale} {H A B M p b : ℕ} {h g c u a d : ℝ}

theorem bill_upper (hH : Up s H h) (hA : Up s A a) (hB : Up s B d)
    (he : ((8:ℝ)^(4*b+7))^2 ≤ s.N^s.ε)
    (hg : a ≤ h+d) :
    Low.bill H A B (4*b) (s.N^(2*s.ε)) ≤ s.N^(3*h+3*a+d+5*s.ε) := by
  have h₁ := ((s.cost (by decide : 40 ≤ 100)).mul (hH.pow 3)).mul
    ((hA.pow 2).mul (hB.mul hA))
  have h₂ := ((s.cost (by decide : 9 ≤ 100)).mul (hH.pow 2)).mul ((hA.pow 2).pow 2)
  let z := 3*h+3*a+d+3*s.ε
  have h₃ := LossPower.prod s.one (Real.rpow_nonneg s.pos.le (2*s.ε)) h₁.val le_rfl
    (z:=z) (by unfold z;push_cast;linarith)
  have h₄ := (h₂.relax (b:=z) (by unfold z;push_cast;linarith [s.ep])).val
  push_cast at h₃ h₄
  have h₅ := LossPower.prod s.one (Real.rpow_nonneg s.pos.le z)
    (le_trans (by norm_num : (2:ℝ) ≤ 100) s.large) le_rfl
    (z:=3*h+3*a+d+4*s.ε) (by unfold z;linarith)
  unfold Low.bill
  apply LossPower.prod s.one (sq_nonneg _) _ he (by linarith : 3*h+3*a+d+4*s.ε+s.ε ≤ _)
  linarith

theorem steps_upper (hH : Up s H h) (hp : Up s p (g+c+2*s.ε))
    (hA : Up s A (h-c+u)) (hB : Up s B (g-c+u))
    (he : ((8:ℝ)^(4*b+7))^2 ≤ s.N^s.ε)
    (hg : 0 ≤ g) (hu : u ≤ g/4-500*s.ε)
    (hr : (M:ℝ)^2 ≤ (p:ℝ)^6 * Low.bill H A B (4*b) (s.N^(2*s.ε))) :
    Up s M (3*h+4*g+c-900*s.ε) := by
  have hh := bill_upper hH hA hB he (by linarith)
  have hw := (hp.pow 6).val
  rw [Nat.cast_pow] at hw
  have hd : 0 ≤ Low.bill H A B (4*b) (s.N^(2*s.ε)) := by
    have := s.pos
    unfold Low.bill
    positivity
  have ht : Up s (M^2) (6*h+8*g+2*c-1800*s.ε) := by
    constructor
    rw [Nat.cast_pow]
    exact hr.trans (LossPower.prod s.one hd hw hh (by push_cast;linarith [s.ep]))
  exact ht.square (by linarith)

end Turaudit.Rect
