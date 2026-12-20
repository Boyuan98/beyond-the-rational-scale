module

public import Audit.FiniteMoments
public import Mathlib.Tactic.GCongr

/-! The finite part of §14.6. The moment for all small sets and the
completion bound for each fibre remain explicit hypotheses. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Boundary
open Finset
open scoped Classical

variable {X I J E : Type*}

/-- A cover of the candidates i' by the selected rows through i,C. -/
theorem small (V : Finset I) (Y : Finset X) (B : X → Finset I)
    (hcover : ∀ i ∈ V, ∃ y ∈ Y, i ∈ B y) {p d : ℕ}
    (hy : Y.card ≤ p) (hb : ∀ y ∈ Y, (B y).card ≤ d) : V.card ≤ p*d := by
  have h : V ⊆ Y.biUnion B := fun i hi => mem_biUnion.mpr (hcover i hi)
  apply ((card_le_card h).trans card_biUnion_le).trans
  exact (sum_le_card_nsmul Y (fun y => (B y).card) d hb).trans (Nat.mul_le_mul_right _ hy)

def q (V : Finset I) (w : I → ℝ) (adj : X → I → Prop) (x : X) : ℝ :=
  ∑ i ∈ V with adj x i, w i

theorem weighted (V : Finset I) (A : Finset X) (w : I → ℝ) (adj : X → I → Prop)
    {U D : ℝ} (hw : ∀ i ∈ V, 0 ≤ w i ∧ w i ≤ U)
    (hmom : (∑ x ∈ A, (((V.filter (adj x)).card:ℝ))^2) ≤ D) :
    (∑ x ∈ A, (q V w adj x)^2) ≤ U^2*D := by
  apply le_trans _ (mul_le_mul_of_nonneg_left hmom (sq_nonneg U))
  rw [mul_sum]
  apply sum_le_sum
  intro x _
  rw [← mul_pow]
  have h0 : 0 ≤ q V w adj x := sum_nonneg (fun i hi => (hw i (mem_filter.mp hi).1).1)
  apply pow_le_pow_left₀ h0 _ 2
  calc
    _ ≤ ∑ _ ∈ V.filter (adj x), U := sum_le_sum (fun i hi => (hw i (mem_filter.mp hi).1).2)
    _ = _ := by simp [mul_comm]

theorem tail (A : Finset X) (Q : X → ℝ) {t D : ℝ}
    (ht : 0 < t) (hm : (∑ x ∈ A, (Q x)^2) ≤ D) :
    (∑ x ∈ A with t < Q x, Q x) ≤ D/t := by
  rw [le_div_iff₀ ht, sum_mul]
  apply le_trans _ hm
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg
    (filter_subset (fun x => t < Q x) A) (fun _ _ _ => sq_nonneg _))
  apply sum_le_sum
  intro x hx
  have h := (mem_filter.mp hx).2
  rw [sq]
  exact mul_le_mul_of_nonneg_left h.le (ht.trans h).le

/-- A side and a prescribed witness, each with exactly two possibilities. -/
abbrev Position := Bool × Bool

def removed (A : Finset E) (key : E → J × X) (Q : J → X → ℝ) (t : ℝ) :=
  A.filter fun e => t < Q (key e).1 (key e).2

/-- J indexes the triples (v,i,C), X the opposite coordinate.
The completion bound is required only on indexed fibres of the retained pairs. -/
theorem one_position (A : Finset E) (K : Finset J) (rows : Finset X)
    (key : E → J × X) (Q : J → X → ℝ)
    {t D L : ℝ} (ht : 0 < t) (hl : 0 ≤ L)
    (hkey : ∀ e ∈ A, (key e).1 ∈ K ∧ (key e).2 ∈ rows)
    (hm : ∀ j ∈ K, (∑ x ∈ rows, Q j x ^ 2) ≤ D)
    (hb : ∀ j ∈ K, ∀ x ∈ rows, t < Q j x →
      ((A.filter fun e => key e = (j,x)).card:ℝ) ≤ Q j x*L) :
    ((removed A key Q t).card:ℝ) ≤ K.card * (D/t) * L := by
  let bad := (K ×ˢ rows).filter fun a => t < Q a.1 a.2
  have heq : removed A key Q t = A.filter fun e => key e ∈ bad := by
    ext e
    simp only [removed,bad,mem_filter,mem_product]
    exact ⟨fun h => ⟨h.1,hkey e h.1,h.2⟩,fun h => ⟨h.1,h.2.2⟩⟩
  rw [heq,← sum_card_fiberwise_eq_card_filter,Nat.cast_sum]
  calc
    _ ≤ ∑ a ∈ bad, Q a.1 a.2 * L := by
      apply sum_le_sum
      rintro ⟨j,x⟩ ha
      obtain ⟨h,t'⟩ := mem_filter.mp ha
      obtain ⟨h1,h2⟩ := mem_product.mp h
      exact hb j h1 x h2 t'
    _ ≤ _ := by
      rw [← sum_mul]
      apply mul_le_mul_of_nonneg_right _ hl
      unfold bad
      rw [sum_filter,sum_product]
      have hh : ∀ j ∈ K,
          (∑ x ∈ rows, if t < Q j x then Q j x else 0) ≤ D/t := by
        intro j hj
        rw [← sum_filter]
        exact tail rows (Q j) ht (hm j hj)
      simpa only [nsmul_eq_mul] using (sum_le_card_nsmul K _ _ hh)

theorem four_positions (A : Finset E) (key : Position → E → J × X)
    (Q : Position → J → X → ℝ) (t C : ℝ)
    (h : ∀ u, ((removed A (key u) (Q u) t).card:ℝ) ≤ C) :
    ∃ keep : Finset E, keep ⊆ A ∧ ((A \ keep).card:ℝ) ≤ 4*C ∧
      ∀ e ∈ keep, ∀ u, Q u (key u e).1 (key u e).2 ≤ t := by
  let U := univ.biUnion fun u => removed A (key u) (Q u) t
  refine ⟨A \ U,sdiff_subset,?_,?_⟩
  · have hsub : A \ (A \ U) ⊆ U := by
      intro a ha
      obtain ⟨hA,hn⟩ := mem_sdiff.mp ha
      by_contra hnU
      exact hn (mem_sdiff.mpr ⟨hA,hnU⟩)
    have hcard : (A \ (A \ U)).card ≤ ∑ u, (removed A (key u) (Q u) t).card :=
      (card_le_card hsub).trans card_biUnion_le
    apply le_trans (Nat.cast_le.mpr hcard)
    rw [Nat.cast_sum]
    exact (sum_le_sum (s := univ) (fun u _ => h u)).trans
      (by simp [Position])
  · intro e he u
    obtain ⟨ha,hn⟩ := mem_sdiff.mp he
    by_contra! hgt
    exact hn (mem_biUnion.mpr ⟨u,mem_univ _,mem_filter.mpr ⟨ha,hgt⟩⟩)

theorem prescribed (A : Finset E) (key : E → J × X) (Q : J → X → ℝ)
    {t p : ℝ} (ht : 0 ≤ t)
    (hkeep : ∀ e ∈ A, Q (key e).1 (key e).2 ≤ t)
    (fibre : Finset E) (hs : fibre ⊆ A)
    (hcost : ∀ e ∈ fibre, (fibre.card:ℝ) ≤ Q (key e).1 (key e).2 * p^2) :
    (fibre.card:ℝ) ≤ t*p^2 := by
  rcases fibre.eq_empty_or_nonempty with h|⟨e,he⟩
  · rw [h,card_empty,Nat.cast_zero]
    positivity
  exact (hcost e he).trans (mul_le_mul_of_nonneg_right (hkeep e (hs he)) (sq_nonneg p))

end Turaudit.Boundary
