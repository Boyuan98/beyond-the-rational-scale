module

public import Audit.TableRound

/-! The mass bound pays both the diagonal of two-edge walks and incidences crowded above the rounded threshold. The same units expose the statement with epsilon. -/
@[expose] public section
set_option autoImplicit false
set_option exponentiation.threshold 50000
noncomputable section
namespace Turaudit.Boards
open SimpleGraph Finset Filter Real
open scoped Classical
variable {N e b h : ℝ} {k n q : ℕ} {s : UnitScale}
variable {V : Type*} [Fintype V] {G : SimpleGraph V}

theorem Ranges.small_q (w : Ranges N e b s q) : q ≤ s.M 1 0 := by
  have he := w.ep
  have hu := w.qmax.trans (w.lower 1 0 (by push_cast; linarith [w.reserve]))
  exact_mod_cast hu

theorem Ranges.paths (w : Ranges N e b s q) (hv : (Fintype.card V:ℝ) ≤ N^2)
    (hd : ∀ x, (G.degree x:ℝ) ≤ N^(1+e)) (ht : (heavy G 2:ℝ) ≤ N^(4-b)) :
    (Low.paths G 2).card ≤ s.M 3 0*q := by
  have hn := w.positive
  have hh : (∑ x, (G.degree x:ℝ)) ≤ N^(4-b) := by
    have hg := sum_le_card_nsmul univ (fun x => (G.degree x:ℝ)) (N^(1+e)) (fun x _ => hd x)
    rw [nsmul_eq_mul,card_univ] at hg
    refine hg.trans (LossPower.prod w.one (A:=2) (by positivity) ?_ le_rfl ?_)
    · exact (show (Fintype.card V:ℝ) ≤ N^(2:ℝ) by rwa [rpow_two])
    · linarith [w.minor,w.small]
  have ha : ((Low.paths G 2).card:ℝ) ≤ 2*N^(4-b) := by
    rw [Low.path_count]
    push_cast
    linarith
  have h₁ : N^(4-b+e) ≤ (s.M 3 0:ℝ)*q := by
    have he := w.ep
    apply (rpow_le_rpow_of_exponent_le w.one.le
      (show 4-b+e ≤ (3-3012*e)+(1-b/2-e) by linarith [w.reserve])).trans
    rw [rpow_add hn]
    exact mul_le_mul (w.lower 3 0 (by push_cast;linarith)) w.qmin (by positivity) (by positivity)
  have h₂ : ((Low.paths G 2).card:ℝ) ≤ (s.M 3 0:ℝ)*q := by
    apply ha.trans
    apply le_trans _ h₁
    rw [rpow_add hn,mul_comm (N^(4-b))]
    exact mul_le_mul_of_nonneg_right (by linarith [w.large]) (by positivity)
  exact_mod_cast h₂

theorem Ranges.load (w : Ranges N e b s q)
    (hp : (Low.paths G 2).card ≤ s.M 3 0*q) : (Low.crowded G 2 q).card ≤ s.M 3 0 := by
  have hq : (0:ℝ)<q := (rpow_pos_of_pos w.positive _).trans_le w.qmin
  exact Nat.le_of_mul_le_mul_right ((Low.crowded_count G 2 q).trans hp) (by exact_mod_cast hq)

theorem Ranges.degree_lower (w : Ranges N e b s q) : N^(1-epsilon) ≤ s.u :=
  (rpow_le_rpow_of_exponent_le w.one.le (show 1-epsilon ≤ 1-1004*e by linarith [w.ep,w.slack])).trans w.umin

theorem Ranges.paths_lower (w : Ranges N e b s q) : N^(3-epsilon) ≤ (s.M 3 0:ℝ) :=
  w.lower 3 0 (by push_cast;linarith [w.ep,w.slack])

end Turaudit.Boards
