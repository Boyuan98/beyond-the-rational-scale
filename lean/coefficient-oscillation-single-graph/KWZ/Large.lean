import KWZ.Rate
import KWZ.Bands
import KWZ.Witness

/-!
# A cubic codegree bound by counting assignments of H₅₈'s point set
No choice of a random subset or binomial-coefficient computation is needed.
-/
namespace KWZ.Codegree
open SimpleGraph Finset Fixed Uniform Transition
open scoped Classical
noncomputable section
variable {X Y : Type*} [Fintype X] [Fintype Y] {G : SimpleGraph X} {A D : ℝ}

lemma count_inj {p : X → Prop} {q : Y → Prop} (f : X → Y)
    (hf : ∀ x y, p x → p y → f x = f y → x = y)
    (h : ∀ x, p x → q (f x)) : num p ≤ num q := by
  rw [num_eq,num_eq,Nat.cast_le]
  apply card_le_card_of_injOn f
  · intro x hx
    exact mem_filter.mpr ⟨mem_univ _,h _ (mem_filter.mp hx).2⟩
  · intro x hx y hy
    exact hf x y (mem_filter.mp hx).2 (mem_filter.mp hy).2

lemma noninjective [Nonempty Y] :
    rate (fun f : Point → Y => ¬Function.Injective f) ≤ (size Point)^2 * (1 / size Y) := by
  let p := fun t : Point × Point => fun f : Point → Y => t.1 ≠ t.2 ∧ f t.1 = f t.2
  have hc (t : Point × Point) : rate (p t) ≤ 1 / size Y := by
    by_cases he : t.1 = t.2
    · simp only [p,he,ne_eq,not_true_eq_false,false_and,rate_false]
      exact div_nonneg zero_le_one (size_nn _)
    · have hh := coord₂ he (fun a : Y × Y => a.1 = a.2)
      rw [rate_diag] at hh
      exact (rate_le (fun _ hx => hx.2)).trans hh.le
  apply le_trans _ ((rate_union hc).trans_eq (by rw [size_prod,sq]))
  apply rate_le
  intro f hf
  unfold Function.Injective at hf
  push Not at hf
  obtain ⟨x,y,he,hn⟩ := hf
  exact ⟨(x,y),hn,he⟩

def scarce (G : SimpleGraph X) (j : Y → X) (t : Triple Y) :=
  deficit G (j t.1,j t.2.1,j t.2.2)

lemma random_deficit (hg : H.Free G) (j : Y → X) (hj : Function.Injective j)
    (hy : 61250 ≤ size Y) :
    (size Y)^3 ≤ 464 * num (scarce G j) := by
  have hp : 0 < size Y := by linarith
  haveI : Nonempty Y := Fintype.card_pos_iff.mp (Nat.cast_pos.mp hp)
  let p := fun w : Witness => fun f : Point → Y => deficit G (request (j ∘ f) w)
  have h (w : Witness) : rate (p w) ≤ rate (scarce G j) := by
    obtain ⟨h₁,h₂,h₃⟩ := block_ne w.1 w.2.1
    exact (coord₃ h₁ h₂ h₃ (scarce G j)).le
  have hall : 1 ≤ rate (fun f : Point → Y => ¬Function.Injective f) +
      rate (fun f => ∃ w, p w f) := by
    rw [← rate_true (X := Point → Y)]
    apply rate_cover
    intro f _
    by_cases hf : Function.Injective f
    · exact Or.inr (has_deficit hg (j ∘ f) (hj.comp hf))
    · exact Or.inl hf
  have he : 1 ≤ (size Point)^2 * (1 / size Y) + size Witness * rate (scarce G j) :=
    hall.trans (add_le_add noninjective (rate_union h))
  have hc : (size Point)^2 * (1 / size Y) ≤ 1/2 := by
    have heq : size Point = 175 := by rw [size,card_point]; norm_num
    rw [heq,← mul_div_assoc,div_le_iff₀ hp]
    linarith only [hy]
  have hw : size Witness = 232 := by rw [size,card_witness]; norm_num
  rw [hw] at he
  have ht : 1 ≤ 464 * rate (scarce G j) := by linarith only [hc,he]
  rw [rate,← mul_div_assoc,le_div_iff₀ (size_pos _),one_mul] at ht
  unfold Triple at ht
  rw [size_prod,size_prod] at ht
  linarith only [ht]

def bad3 (G : SimpleGraph X) (x y : X) (t : Triple X) :=
  sees G x t ∧ sees G y t ∧ deficit G t

lemma bad3_per (hg : H.Free G) (x y : X) (hr : 61250 ≤ r G (x,y)) :
    (r G (x,y))^3 ≤ 464 * num (bad3 G x y) := by
  let U := S G (x,y)
  have hs : size U = r G (x,y) := by rw [size,Fintype.card_coe,r_card]
  have hu := random_deficit hg (fun z : U => z.val) Subtype.val_injective (hs.symm ▸ hr)
  rw [hs] at hu
  apply hu.trans
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  let f := fun t : Triple U => (t.1.val,t.2.1.val,t.2.2.val)
  apply count_inj f
  · intro t t' _ _ he
    exact Prod.ext (Subtype.ext (congrArg Prod.fst he))
      (Prod.ext (Subtype.ext (congrArg (fun t => t.2.1) he))
        (Subtype.ext (congrArg (fun t => t.2.2) he)))
  · rintro ⟨a,b,c⟩ h
    have ha := (mem_S _ _ _).mp a.property
    have hb := (mem_S _ _ _).mp b.property
    have hc := (mem_S _ _ _).mp c.property
    exact ⟨⟨ha.1.symm,hb.1.symm,hc.1.symm⟩,⟨ha.2.symm,hb.2.symm,hc.2.symm⟩,h⟩

lemma bad3_sum (G : SimpleGraph X) (x : X) :
    ∑ y, num (bad3 G x y) ≤ 407 * (deg G x)^3 := by
  have hc : num (sees G x) = (deg G x)^3 := by
    have h := num_prod (G.Adj x) (fun z : X × X => G.Adj x z.1 ∧ G.Adj x z.2)
    rw [num_prod (G.Adj x) (G.Adj x)] at h
    unfold sees deg
    rw [h]
    ring
  rw [← hc,mul_comm,← num_sum]
  unfold num
  rw [sum_comm]
  apply sum_le_sum
  intro t _
  by_cases ht : sees G x t
  · rw [pay_yes ht]
    by_cases hd : deficit G t
    · apply le_trans _ (le_of_lt hd)
      exact num_mono fun y h => h.2.1
    · simp [bad3,hd]
  · simp [bad3,ht]

theorem huge_bound (hg : H.Free G) (hc : Cap G D) (ha : 61250 ≤ A^2) :
    A^4 * (∑ p, pay (huge G A p) (r G p)) ≤
      188848 * (Fintype.card X:ℝ) * D^3 := by
  have hp (x y : X) : A^4 * pay (huge G A (x,y)) (r G (x,y)) ≤
      464 * num (bad3 G x y) := by
    rw [← mul_pay]
    refine pay_test (mul_nonneg (by norm_num) (num_nn _)) fun h => ?_
    apply le_trans _ (bad3_per hg x y (ha.trans h.2.le))
    have ht := mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (sq_nonneg _) h.2.le 2) (r_nn G (x,y))
    linarith only [ht]
  rw [Fintype.sum_prod_type,mul_sum]
  calc
    _ ≤ ∑ x : X, 188848 * D^3 := by
      apply sum_le_sum
      intro x _
      rw [mul_sum]
      apply (sum_le_sum fun y _ => hp x y).trans
      rw [← mul_sum]
      have hs := pow_le_pow_left₀ (deg_nn G x) (hc x) 3
      linarith only [bad3_sum G x,hs]
    _ = _ := by rw [sum_const,card_univ,nsmul_eq_mul]; ring

end
end KWZ.Codegree
