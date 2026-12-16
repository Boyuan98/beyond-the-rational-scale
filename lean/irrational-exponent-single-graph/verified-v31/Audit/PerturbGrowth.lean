module

public import Audit.PerturbRandom
public import Audit.Scale

/-! The exact power margin for the random starting pair and the additive covering step. All thresholds are uniform in the field and the rich line. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Perturb
open Finset Matrix Fibre Slice OrbitRows
open scoped Classical
open Real Filter
variable {k b q v s : ℕ}

def loss (k : ℕ) := (1:ℝ)/(2*k)
def expected (k b : ℕ) := 1+beta k*b-b

theorem margin (hk : 1<k) (hb : b*117+1=k) : loss k < expected k b := by
  have hk' : (0:ℝ)<k := by exact_mod_cast (show 0<k by omega)
  have he : (b:ℝ)*117+1=k := by exact_mod_cast hb
  unfold loss expected beta gamma
  field_simp
  nlinarith [congrArg (fun y : ℝ => y*k) he]

theorem lower {x V : ℝ} (hx : 0<x) (hv : x^(beta k)≤V) (b : ℕ) :
    x^(expected k b)*x^b≤x*V^b := by
  rw [←rpow_natCast x b,←rpow_add hx,expected,sub_add_cancel,rpow_add hx,rpow_one,
    rpow_mul_natCast hx.le]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (rpow_nonneg hx.le _) hv b) hx.le

theorem large (hk : 1<k) (hq : (1:ℝ)<q) (hs : (q:ℝ)^(loss k)≤s) : q<s^(3*k) := by
  have hk' : (0:ℝ)<k := by exact_mod_cast (show 0<k by omega)
  have h : (1:ℝ)<loss k*(↑(3*k:ℕ):ℝ) := by
    unfold loss
    push_cast
    field_simp
    linarith
  have he : (q:ℝ)<(s:ℝ)^(3*k) := by
    apply lt_of_lt_of_le _ (pow_le_pow_left₀ (rpow_nonneg (Nat.cast_nonneg _) _) hs (3*k))
    rw [←rpow_mul_natCast (Nat.cast_nonneg _)]
    exact lt_of_eq_of_lt (rpow_one _).symm (rpow_lt_rpow_of_exponent_lt hq h)
  exact_mod_cast he

end Turaudit.Perturb
