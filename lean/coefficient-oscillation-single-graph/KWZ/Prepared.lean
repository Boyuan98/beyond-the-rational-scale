import KWZ.Connect

/-! # A graph with nearly maximal degree sum passes all finite stability tests -/
namespace KWZ.Extract
open SimpleGraph Finset Uniform Stability Equiv
open scoped Classical
noncomputable section
variable {X : Type} [Fintype X] [Nonempty X] {G : SimpleGraph X} {ε : ℝ}

lemma Near.pairs_test (h : Near G ε) {p : X × X → Prop}
    (hp : ∀ x, covered G x → p x) {m : ℕ} (hm : (m:ℝ) * (1893120*ε) ≤ 1) :
    m * err p ≤ (Fintype.card X)^2 := by
  have ht : rate (fun x => ¬p x) ≤ 1893120*ε :=
    (rate_le (q := fun x => ¬covered G x) (fun x hx => mt (hp x) hx)).trans h.holes
  have he := rate_err (p := p) m ((mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg m)).trans hm)
  rwa [Fintype.card_prod,← sq] at he

theorem Near.prepared [DecidableRel G.Adj] (h : Near G ε)
    (he : 10^200 * ε ≤ 1) : Prepared G := by
  have hu (c : ℝ) (hc : c ≤ 10^200) : c * ε ≤ 1 :=
    (mul_le_mul_of_nonneg_right hc h.pos.le).trans he
  refine ⟨h.degrees (hu _ (by norm_num [precision])),rows G,rows_invol G,?_,?_,?_⟩
  · apply h.pairs_test
    · rintro ⟨x,y⟩ ⟨z,hz⟩
      exact Strong.dual hz
    · rw [← mul_assoc]
      exact hu _ (by norm_num [precision])
  · unfold symmetryErrors
    apply h.pairs_test (fun _ => covered_symm)
    rw [← mul_assoc]
    exact hu _ (by norm_num [tests,denom])
  · have hm : (tests:ℝ) * (220000000 * ε) ≤ 1 := by
      rw [← mul_assoc]
      exact hu _ (by norm_num [tests,denom])
    have hx := rate_err (p := experiment (rows G) (middleWord (rows G))) tests
      ((mul_le_mul_of_nonneg_left h.test (Nat.cast_nonneg tests)).trans hm)
    simp only [Fintype.card_prod] at hx
    exact hx.trans_eq (by ring)

end
end KWZ.Extract
