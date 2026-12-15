import KWZ.Rectangle

/-!
# From the two sampled rows to the affine representation
For H₅₈, I indexes the 55 shared internal choices, and W i is the
product of the corresponding 55 involutions in traversal order.
-/
namespace KWZ.Stability
open Equiv Finset
noncomputable section
universe w
variable {X : Type w} {I : Type*} [Fintype X] [Fintype I]

def rowPair (T : X → Perm X) (P : Perm X) (xy : X × X) : Prop :=
  T (T xy.1 (P xy.1)) xy.2 = P xy.2

omit [Fintype X] in
theorem rowPair_of_closing {T : X → Perm X} {P : Perm X} {x y v : X}
    (hx : T x (P x) = v) (hy : T v y = P y) : rowPair T P (x,y) := by
  change T (T x (P x)) y = P y
  rw [hx,hy]

def experiment (T : X → Perm X) (W : I → Perm X) (z : I × (X × X) × (X × X)) : Prop :=
  rowPair T (T z.2.1.1 * W z.1 * T z.2.1.2) z.2.2

lemma to_rectangle (T : X → Perm X) (W : I → Perm X) (u : ℕ)
    (hn : 0 < Fintype.card X) (hnI : 0 < Fintype.card I)
    (he : err (experiment T W) ≤ Fintype.card I * (Fintype.card X * (u+1) * u^2)) :
    ∃ i, err (rectangle T (W i) u) ≤ u^2 := by
  obtain ⟨i,hi⟩ := small_row (experiment T W) hnI
  have hs := Nat.le_of_mul_le_mul_left (hi.trans he) hnI
  rw [err_prod] at hs
  refine ⟨i,Nat.le_of_mul_le_mul_left (le_trans ?_ hs) (Nat.mul_pos hn (Nat.succ_pos u))⟩
  rw [err,mul_sum]
  apply sum_le_sum
  intro z _
  by_cases hz : rectangle T (W i) u z
  · rw [cost,if_pos hz,mul_zero]; exact Nat.zero_le _
  rw [cost,if_neg hz,mul_one,err_prod]
  let P := T z.1 * W i * T z.2
  have h (x : X) : u+1 ≤ ham (T (T x (P x))) P := by
    rw [ham_symm]
    exact Nat.lt_of_not_ge (fun h => hz ⟨T x (P x),h⟩)
  have hsum := sum_le_sum (s := univ) (fun x _ => h x)
  rw [sum_const,card_univ,smul_eq_mul] at hsum
  exact hsum

theorem sample_recovery {T : X → Perm X} {W : I → Perm X} {u t : ℕ}
    (hi : ∀ x y, T x (T x y) = y) (hnI : 0 < Fintype.card I)
    (hn : 192*t < Fintype.card X) (hut : u ≤ t) (hscale : 9*u*(Fintype.card X)^2 ≤ t^3)
    (hs : symmetryErrors T ≤ u^2)
    (he : err (experiment T W) ≤ Fintype.card I * (Fintype.card X * (u+1) * u^2)) :
    ∃ (K : Type w) (_ : AddCommGroup K) (_ : Finite K)
      (U : X → Prop) (φ : X → K) (h : K),
      err U ≤ 3*t ∧ Set.InjOn φ {x | U x} ∧
      Fintype.card X ≤ Nat.card K + 3*t ∧
      Nat.card K * Fintype.card X ≤ Fintype.card X * Fintype.card X + Nat.card K * (6*t) ∧
      err (tripleLaw φ U T h) ≤ 2*(u^2 + 36*t*Fintype.card X) := by
  obtain ⟨_,hr⟩ := to_rectangle T W u (by omega) hnI he
  exact rectangle_recovery hi hn hut hscale hs hr

end
end KWZ.Stability
