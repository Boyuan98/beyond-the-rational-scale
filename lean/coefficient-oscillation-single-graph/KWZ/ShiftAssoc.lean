import KWZ.Reverse

/-!
# Four defined calls and one commutation test
For the four-step word, the deterministic double-row error v and missing
input fraction u imply an association failure rate at most 8u+2v.
-/
namespace KWZ.Stability.PartialTable
open Equiv Finset
noncomputable section
universe w
variable {X : Type w} [Fintype X] {s : Table X} {A : X → Perm X}

lemma cost_pair (p q : Prop) : cost (p ∧ q) ≤ cost p + cost q := by
  by_cases hp : p <;> by_cases hq : q <;> simp [hp,hq,cost]

lemma cost_five {p q r s t u : Prop} (h : p ∧ q ∧ r ∧ s ∧ t → u) :
    cost u ≤ cost p + (cost q + (cost r + (cost s + cost t))) := by
  have h₁ := cost_pair p (q ∧ r ∧ s ∧ t)
  have h₂ := cost_pair q (r ∧ s ∧ t)
  have h₃ := cost_pair r (s ∧ t)
  have h₄ := cost_pair s t
  exact (cost_mono h).trans (by omega)

omit [Fintype X] in
lemma partial_assoc_cost (h : Extends s A) (hs : ∀ a b, s a b = s b a) (a b x : X) :
    cost (Assoc s ((a,b),x)) ≤ cost (Defined s (a,b)) +
      (cost (Defined s (b,x)) + (cost (Defined s (A a b,x)) +
      (cost (Defined s (a,A b x)) + cost (A a (A x b) = A x (A a b))))) := by
  apply cost_five
  rintro ⟨⟨u,hu⟩,⟨v,hv⟩,⟨w,hw⟩,⟨z,hz⟩,he⟩
  change s a b = some u at hu
  change s b x = some v at hv
  change s (A a b) x = some w at hw
  change s a (A b x) = some z at hz
  rw [h _ _ _ hu] at hw he
  rw [h _ _ _ hv] at hz
  rw [h x b v ((hs x b).trans hv),h a v z hz,h x u w ((hs x u).trans hw)] at he
  exact ⟨u,v,w,hu,hv,hw,he ▸ hz⟩

lemma partial_assoc (h : Extends s A) (hs : ∀ a b, s a b = s b a) :
    err (Assoc s) ≤ 4*Fintype.card X*err (Defined s) + commErrors A := by
  let d := fun a b => cost (Defined s (a,b))
  let g := fun a b x => cost (A a (A x b) = A x (A a b))
  have hd : err (Defined s) = ∑ a, ∑ b, d a b := by rw [err,Fintype.sum_prod_type]
  have he : commErrors A = ∑ a, ∑ b, ∑ x, g a b x := by
    rw [commErrors,Fintype.sum_prod_type]
    apply sum_congr rfl
    intro a _
    rw [sum_comm (s := univ) (t := univ) (f := fun b x => g a b x)]
    rfl
  have h₁ (a : X) : (∑ b, ∑ x, d (A a b) x) = ∑ b, ∑ x, d b x :=
    Equiv.sum_comp (A a) (fun b => ∑ x, d b x)
  have h₂ (a b : X) : (∑ x, d a (A b x)) = ∑ x, d a x := Equiv.sum_comp (A b) (d a)
  rw [err_prod,Fintype.sum_prod_type]
  calc
    _ ≤ ∑ a, ∑ b, ∑ x, (d a b + (d b x + (d (A a b) x + (d a (A b x) + g a b x)))) :=
      sum_le_sum (fun a _ => sum_le_sum (fun b _ => sum_le_sum (fun x _ => partial_assoc_cost h hs a b x)))
    _ = _ := by
      simp only [sum_add_distrib,h₁,h₂,sum_const,card_univ,smul_eq_mul,← mul_sum]
      rw [hd,he]
      ring

omit [Fintype X] in
lemma shift_extends (ht : Turn s) (e : X) :
    Extends (shift s e) (shifted (perm ht) e) := by
  intro a b c h
  obtain ⟨v,hv,hu⟩ := shift_spec h
  change fill s e (fill s a b) = c
  rw [fill_spec hv,fill_spec hu]

lemma total_association (ht : Turn s) (hs : ∀ a b, s a b = s b a) :
    Fintype.card X * (∑ e, err (Assoc (shift s e))) ≤
      8 * (Fintype.card X)^3 * err (Defined s) + 2 * err (experiment (perm ht) (perm ht)) := by
  have h (e : X) : err (Assoc (shift s e)) ≤ 4*Fintype.card X*err (Defined (shift s e)) +
      commErrors (shifted (perm ht) e) := by
    apply partial_assoc (shift_extends ht e)
    intro a b
    rw [shift,shift,hs a b]
  have hc := sum_le_sum (s := univ) (fun e _ => h e)
  rw [sum_add_distrib,← mul_sum] at hc
  apply (Nat.mul_le_mul_left _ hc).trans
  rw [mul_add]
  apply Nat.add_le_add _ (total_reverse (T := perm ht) (inv_fill ht))
  apply le_trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (total_holes ht)))
  exact le_of_eq (by ring)

/-- In proportions the right-hand side is 8 times the missing-pair
fraction plus 2 times the failure fraction on the five independent labels. -/
theorem pick_middle [Nonempty X] (ht : Turn s) (hs : ∀ a b, s a b = s b a) :
    ∃ e, (Fintype.card X)^2 * err (Assoc (shift s e)) ≤
      8 * (Fintype.card X)^3 * err (Defined s) + 2 * err (experiment (perm ht) (perm ht)) := by
  obtain ⟨e,_,he⟩ := univ.exists_min_image (fun e => err (Assoc (shift s e))) univ_nonempty
  have hh := sum_le_sum (s := univ) (fun b hb => he b hb)
  rw [sum_const, card_univ,smul_eq_mul] at hh
  refine ⟨e,?_⟩
  rw [sq,mul_assoc]
  exact (Nat.mul_le_mul_left _ hh).trans (total_association ht hs)

end
end KWZ.Stability.PartialTable
