module

public import Audit.InnerPairs

/-! The exact exponent for the number of lines, with no constant loss. Only extension cardinality and bounded local displays remain as inputs. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Inner
open Finset Local Readout
open scoped Classical
variable {k : ℕ} {R L J : Type} [Field R] [Field L] [Fintype J]
variable {P : Roster k R L J} {Ω : Type*} {Γ : Set (Ω → Prop)}
    {T : Ω → PlaneModel.Tower k} {ψ : ∀ ω, R → (T ω).K}
    {φ : ∀ ω, L → (T ω).a.L}
variable [Fintype L] [Fintype R]
open Real

theorem power_eq {m q : ℕ} (hk : 118≤k) (hm : 0<m) (hq : q=m^k) :
    (q:ℝ)*(m:ℝ)^(k-118) * (m:ℝ)^(1-xi k)=(q:ℝ)^(den k (xi k)/k) := by
  have hp : (0:ℝ)<m := by exact_mod_cast hm
  have hk' : (0:ℝ)<k := by exact_mod_cast (by omega : 0<k)
  rw [hq,Nat.cast_pow,←rpow_natCast_mul hp.le,←rpow_natCast,←rpow_natCast,
    ←rpow_add hp,←rpow_add hp]
  congr 1
  rw [Nat.cast_sub hk,den]
  push_cast
  field_simp
  ring

theorem Display.bound (g : Display P Γ T ψ φ) (hc : Cons Γ (budget k))
    (hk : 118≤k) (hq : Fintype.card R=(Fintype.card L)^k) :
    (Fintype.card J:ℝ) ≤ (Fintype.card R:ℝ)^(den k (xi k)/k) := by
  have h₁ : (Fintype.card J:ℝ) ≤
      Fintype.card R*(Fintype.card L:ℝ)^(k-118)*P.S.card := by
    exact_mod_cast (g.pairs hc)
  have h₂ : (P.S.card:ℝ) ≤ (Fintype.card L:ℝ)^(1-xi k) :=
    g.test.size hc (by omega)
  exact h₁.trans ((mul_le_mul_of_nonneg_left h₂ (by positivity)).trans
    (power_eq hk Fintype.card_pos hq).le)

end Turaudit.Inner
