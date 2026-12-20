module

public import Audit.RichSparse
public import Audit.CubicUniform

/-! The spatial and colour budgets already used by the cubic theorem suffice at every fixed positive accuracy. The length may tend to infinity slowly. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Rich
open Finset SimpleGraph Cubic Rect Real PowScale Filter
open scoped Classical
variable {x : Scale} {n b m : ℕ}

theorem demand_bound (n b : ℕ) : demand n (4*b) ≤ Cubic.bound n b := by
  have hh : demand n (4*b) ≤ demand n (4*b)^2 := Nat.le_self_pow (by decide) _
  unfold Cubic.bound Cubic.coeff
  omega

theorem palette (b : ℕ) : 640*4^(4*b+3) ≤ (8^(4*b+7))^2 := by
  have aux (q : ℕ) : 640*4^q ≤ (8^(q+4))^2 := by
    calc
      _ ≤ 8^4*8^q := Nat.mul_le_mul (by decide) (Nat.pow_le_pow_left (by decide) q)
      _ = 8^(q+4) := by rw [mul_comm,Nat.pow_add]
      _ ≤ _ := Nat.le_self_pow (by decide) _
  rw [show 4*b+7=4*b+3+4 by omega]
  exact aux _

theorem ready (hw : Pairing.Ready m (x.N^(-x.ε)) (x.N^(4:ℝ))) :
    Pairing.Ready m (1/(tune x:ℝ)) (x.N^(4:ℝ)) := by
  intro t ht
  have hn := x.pos
  have hh : 1/(tune x:ℝ) ≤ x.N^(-x.ε) := by
    rw [rpow_neg hn.le]
    exact one_div_le_one_div_of_le (rpow_pos_of_pos hn _) (tuned x).2.val |>.trans_eq
      (one_div _)
  apply lt_of_le_of_lt _ (hw t ht)
  gcongr

variable {X E Y : ℕ → Type*} [∀ i, Fintype (X i)] [∀ i, Fintype (E i)] [∀ i, Fintype (Y i)]
    {B : Base} {a l R : ℕ → ℕ}
    (ha : ∀ i, R0.Legal (a i)) (F : ∀ i, E i → Y i → Prop)
    (G : ∀ i, SimpleGraph (X i)) (D : ∀ i, Pairing.Board (X i) (X i))

theorem setups (h : Physical ha F G D B l R) {ε : ℝ} (he : 0<ε) (he' : ε≤1/10^9) :
    ∀ᶠ i in atTop, ∃ x : Scale, x.N=B.N i ∧ x.ε=ε ∧
      Setup x (a i) (4*blockSize ha F i) (l i) := by
  filter_upwards [h.valid,h.blocks.strict he,h.constants.strict he,h.colours.strict he,
    B.large.eventually (eventually_gt_atTop 1),B.dominates he 100,
    Darts.long_enough h.len he (by norm_num : (0:ℝ) ≤ 3) 4]
    with i hv hb hd hc h₁ hl hw
  let x : Scale := ⟨B.N i,ε,h₁,he,he',hl.le⟩
  refine ⟨x,rfl,rfl,⟨hb⟩,(Up.sub (s:=x) (a:=ε) ⟨hd⟩ (demand_bound _ _)),?_,hv.2.1,ready hw⟩
  have hh : Up x ((8^(4*blockSize ha F i+7))^2) ε := ⟨by push_cast; exact hc⟩
  exact hh.sub (palette _)

end Turaudit.Rich
