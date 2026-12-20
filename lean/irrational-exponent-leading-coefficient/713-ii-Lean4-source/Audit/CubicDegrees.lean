module

public import Audit.CubicTheorem

/-! Recover the D₃ formulation including both sorts, and a bound by the sum of cubed degrees in the ordinary host. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Cubic
open Finset SimpleGraph Rect
open scoped Classical
variable {W P L : Type*} [Fintype W] [Fintype P] [Fintype L]
    {n : ℕ} {hn : R0.Legal n} {G : SimpleGraph W} {I : P → L → Prop}

def degreeCube (J : Reln W) := ∑ x, deg J x^3
def D3 (J : Reln W) := degreeCube J+degreeCube (rev J)

theorem triples_le (J : Reln W) : first J ≤ degreeCube (rev J) := by
  rw [first_eq]
  apply sum_le_sum
  intro i _
  have hh : ordered (nb (rev J) i) ⊆ full (nb (rev J) i) := filter_subset _ _
  exact (card_le_card hh).trans (full_card _).le

omit [Fintype W] in
theorem off_bound (S : Finset W) : S.offDiag.card ≤ S.card^3 := by
  by_cases h : S.card=0
  · simp [card_eq_zero.mp h]
  · have hh := Count.offdiag_identity S
    apply le_trans _ (Nat.pow_le_pow_right (Nat.pos_of_ne_zero h) (by decide : 2 ≤ 3))
    omega

theorem pair_degree (J : Reln W) : cubic J ≤ 5*(third (rev J)+degreeCube (rev J)) := by
  have he := count_dual (fun p => ordered (code J p)) (fun v => (fibre (rev J) v).offDiag) (flip2 J)
  simp_rw [ordered_card] at he
  have h : paths J ≤ degreeCube (rev J) := by
    rw [← rev_rev J,paths_rev,rev_rev]
    exact sum_le_sum fun _ _ => off_bound _
  apply le_trans (sum_le_sum (s:=univ) (fun p _ => Count.cubic (code J p).card))
  rw [← mul_sum,sum_add_distrib,he]
  exact Nat.mul_le_mul_left _ (Nat.add_le_add (sum_le_sum fun _ _ => off_bound _) h)

theorem d3_host {J : Reln W} (hg : Inside G J) : D3 J ≤ ∑ x, G.degree x ^3 := by
  rw [D3,degreeCube,degreeCube,← sum_add_distrib]
  apply sum_le_sum
  intro x _
  by_cases hx : x ∈ rows J
  · have hh : x ∉ rows (rev J) := disjoint_left.mp hg.apart hx
    rw [deg_zero _ hh,zero_pow (by decide : 3≠0),add_zero]
    exact Nat.pow_le_pow_left (hg.degree x) _
  · rw [deg_zero _ hx,zero_pow (by decide : 3≠0),zero_add]
    exact Nat.pow_le_pow_left (hg.dual.degree x) _

theorem degree_moment (e : Glue.Edge I)
    (hf : (Glue.final (Glue.triple (Glue.small hn)) I).Free G)
    {J : Reln W} (h : Inside G J) :
    let b := Glue.avoidSize (Glue.small hn) I
    third J+third (rev J) ≤ coeff n b * D3 J ∧
      cubic J+cubic (rev J) ≤ 5*(coeff n b+1)*D3 J := by
  intro b
  have hx : third J+third (rev J) ≤ coeff n b * D3 J := by
    apply (triples e h hf).trans
    rw [D3,add_comm (degreeCube J)]
    exact Nat.mul_le_mul_left _ (Nat.add_le_add (triples_le J) (triples_le (rev J)))
  have hp := pair_degree J
  have hq := pair_degree (rev J)
  rw [rev_rev] at hq
  refine ⟨hx,?_⟩
  unfold D3 at *
  linarith only [hx,hp,hq]

end Turaudit.Cubic
