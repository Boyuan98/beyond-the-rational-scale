import KWZ.Tables

/-!
# Selection from an almost associative table
For every family of permutations A, all estimates below are finite.
An almost-everywhere symmetric and associative partial operation can use
any permutation extension of each partial row. In the application these
extensions are already specified as products of two involutions.
-/

namespace KWZ.Stability
open Equiv Finset
noncomputable section
variable {X Y : Type*} [Fintype X] [Fintype Y]

lemma err_le_card (p : X → Prop) : err p ≤ Fintype.card X := by
  have := err_compl p
  omega

lemma markov_sum (f : X → ℕ) (t : ℕ) :
    (t+1) * err (fun x => f x ≤ t) ≤ ∑ x, f x := by
  rw [err,mul_sum]
  apply sum_le_sum
  intro x _
  unfold cost
  split <;> simp
  omega

lemma markov_square {p : X × Y → Prop} {t : ℕ} (h : err p ≤ t^2) :
    err (fun x => err (fun y => p (x,y)) ≤ t) ≤ t := by
  apply Nat.le_of_mul_le_mul_left _ (Nat.succ_pos t)
  exact (err_markov p t).trans (h.trans (by nlinarith))

def assocErrors (A : X → Perm X) : ℕ :=
  ∑ z : X × X, ham (A z.1 * A z.2) (A (A z.1 z.2))

def commErrors (A : X → Perm X) : ℕ :=
  ∑ z : X × X, ham (A z.1 * A z.2) (A z.2 * A z.1)

def symRow (A : X → Perm X) (t : ℕ) (a : X) : Prop :=
  err (fun b => A a b = A b a) ≤ t

lemma separate {A : X → Perm X} {t d : ℕ} {a b : X}
    (ha : symRow A t a) (hb : symRow A t b) (hd : ham (A a) (A b) ≤ d)
    (hn : t + (t+d) < Fintype.card X) : a = b := by
  have h := err_and3 (fun x => A a x = A x a) (fun x => A b x = A x b)
    (fun x => A a x = A b x)
  obtain ⟨x,h₁,h₂,h₃⟩ := err_some
    (lt_of_le_of_lt (h.trans (Nat.add_le_add ha (Nat.add_le_add hb hd))) hn)
  exact (A x).injective (h₁.symm.trans (h₃.trans h₂))

theorem select_rows {A : X → Perm X} {t : ℕ}
    (hn : 192*t < Fintype.card X) (hs : symmetryErrors A ≤ t^2)
    (ha : assocErrors A ≤ t^3) : ∃ U, Rows A (3*t) U := by
  let p := fun z : X × X => ham (A z.1 * A z.2) (A (A z.1 z.2)) ≤ t
  let q := fun z : X × X => p (z.2,z.1)
  have hp : err p ≤ t^2 := by
    apply Nat.le_of_mul_le_mul_left _ (Nat.succ_pos t)
    apply le_trans (markov_sum (fun z : X × X => ham (A z.1 * A z.2) (A (A z.1 z.2))) t)
    exact ha.trans (by nlinarith)
  have hq : err q ≤ t^2 := (err_equiv (Equiv.prodComm X X) p).le.trans hp
  let P := fun a => err (fun x => p (a,x)) ≤ t
  let Q := fun a => err (fun x => q (a,x)) ≤ t
  let U := fun a => symRow A t a ∧ P a ∧ Q a
  refine ⟨U,by omega,?_,?_,?_⟩
  · have s : err (symRow A t) ≤ t :=
      markov_square (p := fun z : X × X => A z.1 z.2 = A z.2 z.1) hs
    have h₁ : err P ≤ t := markov_square hp
    have h₂ : err Q ≤ t := markov_square hq
    exact (err_and3 (symRow A t) P Q).trans (by omega)
  · rintro a ⟨h₀,h₁,h₂⟩
    have he := err_and3 (fun x => A a x = A x a) (fun x => p (a,x)) (fun x => q (a,x))
    have hb := he.trans (Nat.add_le_add h₀ (Nat.add_le_add h₁ h₂))
    apply Good.mono (t := t+t+t) _ (by omega)
    constructor
    · apply le_trans (err_mono ?_) (hb.trans (by omega))
      rintro x ⟨_,hx,_⟩
      exact le_trans hx (by omega)
    · apply le_trans (err_mono ?_) (hb.trans (by omega))
      rintro x ⟨hs',hx,hy⟩
      change ham (A x * A a) (A (A x a)) ≤ t at hy
      rw [← hs'] at hy
      exact (via hx (flip_dist hy)).trans (by omega)
  · intro a b ha hb he
    exact separate ha.1 hb.1 he (by omega)

lemma assoc_le_comm (A : X → Perm X) :
    assocErrors A ≤ 2*Fintype.card X*symmetryErrors A + commErrors A := by
  let s := fun a b => cost (A a b = A b a)
  let f := fun a b x => cost (A a (A b x) = A (A a b) x)
  let g := fun a b x => cost (A a (A x b) = A x (A a b))
  have hpt (a b x : X) : f a b x ≤ s b x + s (A a b) x + g a b x := by
    unfold s f g
    by_cases h1 : A b x = A x b
    · by_cases h2 : A (A a b) x = A x (A a b)
      · rw [h1,h2]
        simp [cost]
      · simp only [cost]; split_ifs <;> omega
    · simp only [cost]; split_ifs <;> omega
  have he : assocErrors A = ∑ a, ∑ b, ∑ x, f a b x := by
    rw [assocErrors,Fintype.sum_prod_type]
    rfl
  have hs : symmetryErrors A = ∑ b, ∑ x, s b x := by
    rw [symmetryErrors,err,Fintype.sum_prod_type]
  have he' : commErrors A = ∑ a, ∑ b, ∑ x, g a b x := by
    rw [commErrors,Fintype.sum_prod_type]
    apply sum_congr rfl
    intro a _
    rw [sum_comm (s := univ) (t := univ) (f := fun b x => g a b x)]
    rfl
  rw [he]
  calc
    _ ≤ ∑ a, ∑ b, ∑ x, (s b x + s (A a b) x + g a b x) :=
      sum_le_sum (fun a _ => sum_le_sum (fun b _ => sum_le_sum (fun x _ => hpt a b x)))
    _ = _ := by
      have hh (a : X) : (∑ b, ∑ x, s (A a b) x) = ∑ b, ∑ x, s b x :=
        Equiv.sum_comp (A a) (fun b => ∑ x, s b x)
      simp only [sum_add_distrib,hh,sum_const,card_univ,smul_eq_mul]
      rw [hs,he']
      ring

end
end KWZ.Stability
