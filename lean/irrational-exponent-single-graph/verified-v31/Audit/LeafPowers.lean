module

public import Audit.LeafAmbient

/-! An intermediate point bound of N^1.975 leaves a strict margin for the subsequent lower bound on the number of lines. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.LeafSupply
open SimpleGraph Finset Transport Boards Real Filter
open scoped Classical
variable {W : Type*} [Fintype W] {G : SimpleGraph W} {q K : ℕ} {s : UnitScale}
    {T : Tables s G q} {N h b₀ : ℝ} {A B P L F : Finset W} {x y z a b j : W}
variable {u v : Cell W} {e f : Leaf W} {J I : Finset (Leaf W)}

def pointMin (N : ℝ) := N^((1975:ℝ)/1000)

theorem threshold_room (hn : Routing.Large N) : 4*threshold N ≤ low N :=
  (hn.gain (by norm_num) (by norm_num [epsilon])).le

theorem side_room (hn : Routing.Large N) : threshold N ≤ sideMin N :=
  rpow_le_rpow_of_exponent_le hn.one.le (by norm_num)

theorem point_room (hn : Routing.Large N) : sideMin N ≤ pointMin N :=
  rpow_le_rpow_of_exponent_le hn.one.le (by norm_num)

theorem leaf_room (hn : Routing.Large N) : 2*richMin N ≤ leafMin N :=
  (hn.gain (by norm_num) (by norm_num [epsilon])).le

theorem side_leaf (hn : Routing.Large N) : sideMin N ≤ leafMin N :=
  rpow_le_rpow_of_exponent_le hn.one.le (by norm_num)

theorem side_noise (hn : Routing.Large N) :
    16*(N^2*threshold N) ≤ low N*sideMin N := by
  unfold threshold low sideMin
  rw [← rpow_two,← rpow_add hn.pos,← rpow_add hn.pos]
  exact (hn.gain (by norm_num) (by norm_num [epsilon])).le

theorem to_points (hn : Routing.Large N) :
    2*(pointMin N*high N) ≤ low N*richMin N := by
  unfold pointMin high low richMin
  rw [← rpow_add hn.pos,← rpow_add hn.pos]
  exact (hn.gain (by norm_num) (by norm_num [epsilon])).le

theorem to_lines (hn : Routing.Large N) :
    2*(sideMin N*high N) ≤ low N*pointMin N := by
  unfold pointMin high low sideMin
  rw [← rpow_add hn.pos,← rpow_add hn.pos]
  exact (hn.gain (by norm_num) (by norm_num [epsilon])).le

theorem Ambient.noise (h₀ : Ambient G N h q) {r : ℝ} (hr : sideMin N ≤ r) :
    16*((Fintype.card W:ℝ)*threshold N) ≤ h*r := by
  have ht : 0≤threshold N := rpow_nonneg h₀.large.pos.le _
  have hs : 0≤sideMin N := rpow_nonneg h₀.large.pos.le _
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h₀.order ht)
    (by norm_num)).trans ((side_noise h₀.large).trans (mul_le_mul h₀.lower hr hs h₀.pos.le))

end Turaudit.LeafSupply
