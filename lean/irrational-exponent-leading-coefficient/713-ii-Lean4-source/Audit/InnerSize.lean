module

public import Audit.InnerBatch

/-! Small input sets meet the required upper bound directly. Thus we need no lower size hypothesis on the recovered family of lines at this stage. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Inner
open Finset Local Readout
open scoped Classical
variable {k b : ℕ} {L : Type} [Field L]
    {Ω : Type*} {Γ : Set (Ω → Prop)} {A : Ω → Lab k}
    {φ : ∀ ω, L → (A ω).L}
variable [Fintype L] {D : Data L} (g : Test D Γ A φ) (hc : Cons Γ (budget k))
open Real

theorem tiny (hk : 0<k) : (9/10:ℝ) ≤ 1-xi k := by
  have hm : (1:ℝ) ≤ k := by exact_mod_cast hk
  have hz : Real.sqrt 2<2 := (sqrt_lt (by norm_num) (by norm_num)).mpr (by norm_num)
  suffices xi k ≤ 1/10 by linarith
  rw [xi,div_le_iff₀ (by exact_mod_cast C_pos hk : (0:ℝ)<C k)]
  simp only [C,Nat.cast_mul,Nat.cast_ofNat]
  linarith

theorem large {m n : ℕ} (hm : 1≤m) (hn : (m:ℝ)^(9/10:ℝ) < n) : m<n^2 := by
  have h₁ : (1:ℝ)≤m := by exact_mod_cast hm
  have h₂ : (0:ℝ)≤m := by positivity
  have hp : (0:ℝ)≤(m:ℝ)^(9/10:ℝ) := by positivity
  have he : (m:ℝ) ≤ ((m:ℝ)^(9/10:ℝ))^2 := by
    rw [← rpow_mul_natCast h₂]
    exact (rpow_one _).symm.le.trans (rpow_le_rpow_of_exponent_le h₁ (by norm_num))
  have : (m:ℝ)<(n:ℝ)^2 := by nlinarith
  exact_mod_cast this

include g hc in
theorem Test.size (hk : 0<k) :
    (D.S.card:ℝ) ≤ (Fintype.card L:ℝ)^(1-xi k) := by
  have hm : 1≤Fintype.card L := Fintype.card_pos
  rcases le_or_gt (D.S.card:ℝ) ((Fintype.card L:ℝ)^(9/10:ℝ)) with hs|hs
  · exact hs.trans (rpow_le_rpow_of_exponent_le (by exact_mod_cast hm) (tiny hk))
  obtain ⟨e,he⟩ := g.batch hc (large hm hs)
  exact arithmetic hk (D.table e) he hs.le

end Turaudit.Inner
