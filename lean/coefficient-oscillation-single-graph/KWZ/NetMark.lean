import KWZ.Specified

/-! # A symmetric network with parallel short-row completions -/
namespace KWZ.Short
open SimpleGraph Finset Uniform Transition KWZ.Walk Codegree
open scoped Classical
noncomputable section
variable {X : Type} [Fintype X] {G : SimpleGraph X} {c : X → Bool}
    {u v w : X × X} {a : Joint X} {D : ℝ}

def bridge (G : SimpleGraph X) (c : X → Bool) : Net (X × X) (Joint X) :=
  fun u v a => pay (Link G c u v a) 1 / size (Joint X)

lemma bridge_nn (G : SimpleGraph X) (c : X → Bool) (u v : X × X) (a : Joint X) :
    0 ≤ bridge G c u v a := div_nonneg (pay_nonneg _ zero_le_one) (size_nn _)

lemma Link.of_bridge (h : bridge G c u v a ≠ 0) : Link G c u v a := by
  by_contra hn
  exact h (by simp [bridge,hn])

lemma Link.unique (h : Link G c u v a) (h' : Link G c u w a) : v = w := by
  rcases h.2 with ⟨hu,hv⟩|⟨hu,hv⟩ <;> rcases h'.2 with ⟨ht,hw⟩|⟨ht,hw⟩ <;> grind

lemma admissible (G : SimpleGraph X) (c : X → Bool) :
    Admissible (bridge G c) resident (packet G) 6 := by
  refine ⟨bridge_nn G c,?_,?_,?_,fun _ _ _ h => (Link.of_bridge h).nodup,
    fun _ _ _ h => (Link.of_bridge h).disjoint⟩
  · intro u v a
    rw [bridge,bridge,show Link G c u v a = Link G c v u a from
      propext ⟨Link.flip,Link.flip⟩]
  · intro x
    have h' := card_insert_le x.1 ({x.2} : Finset X)
    rw [card_singleton] at h'
    unfold resident
    exact (Nat.cast_le.mpr h').trans (by norm_num)
  · intro a
    have ht : #(packet G a) ≤ 5 := by
      apply card_image_le.trans
      rw [card_univ]
      decide
    exact_mod_cast (show #(packet G a) ≤ 6 by omega)

lemma bridge_total (G : SimpleGraph X) (c : X → Bool) :
    rate (keep G c) ≤ ∑ u, row (bridge G c) u := by
  simp only [row]
  have hx (u : X × X) : (∑ v, ∑ a, bridge G c u v a) = ∑ a, ∑ v, bridge G c u v a := sum_comm
  simp_rw [hx]
  rw [sum_comm,rate,num,sum_divide]
  apply sum_le_sum
  intro a _
  have hn := bridge_nn G c
  apply le_trans _ (single_le_sum (f := fun u => ∑ v, bridge G c u v a)
    (fun u _ => sum_nonneg fun v _ => hn _ _ _) (mem_univ (corner G a 0)))
  apply le_trans _ (single_le_sum (f := fun v => bridge G c (corner G a 0) v a)
    (fun v _ => hn _ _ _) (mem_univ (corner G a 1)))
  apply div_le_div_of_nonneg_right _ (size_nn _)
  exact pay_mono (fun ha => ⟨ha,.inl ⟨rfl,rfl⟩⟩) zero_le_one

lemma bridge_avoid (G : SimpleGraph X) (c : X → Bool) (u : X × X)
    (Q : X × X → X × X → Joint X → Prop) (P : Joint X → Prop)
    (h : ∀ v a, Link G c u v a → Q u v a → P a) :
    avoid (bridge G c) Q u ≤ rate P := by
  rw [avoid,row,sum_comm,rate,num,sum_divide]
  apply sum_le_sum
  intro a _
  by_cases hx : ∃ v, Link G c u v a ∧ Q u v a
  · obtain ⟨v,hv,hq⟩ := hx
    rw [sum_eq_single v,pay_yes (h v a hv hq)]
    · simp [restricted,bridge,hq,hv]
    · intro w _ hn
      have hw : ¬ Link G c u w a := fun h' => hn (h'.unique hv)
      simp [restricted,bridge,hw]
    · simp
  · push Not at hx
    apply le_trans _ (div_nonneg (pay_nonneg _ zero_le_one) (size_nn _))
    apply sum_nonpos
    intro v _
    by_cases hv : Link G c u v a
    · simp [restricted,hx v hv]
    · simp [restricted,bridge,hv]

lemma bridge_diffuse [Nonempty X] (hc : Cap G D) (hD : 1 ≤ D) (c : X → Bool)
    (x : X) (u : X × X) (Q : X × X → X × X → Joint X → Prop)
    (hh : ∀ v a, Q u v a → x ∈ resident v ∨ x ∈ packet G a) :
    avoid (bridge G c) Q u ≤ 30*D / (size X)^3 := by
  let P := fun i => prescribed G i u (options G u x)
  apply le_trans (bridge_avoid G c u Q (fun a => P 0 a ∨ P 1 a) ?_) ((rate_or _ _).trans _)
  · intro v a ha hq
    have h := ha.option (hh v a hq)
    rcases ha.2 with ⟨he,_⟩|⟨he,_⟩
    · exact Or.inl ⟨h,ha.1.1.1.1.1,ha.1.1.1.2.1.1,he.symm⟩
    · exact Or.inr ⟨h,ha.1.1.1.1.1,ha.1.1.1.2.1.1,he.symm⟩
  · unfold P
    apply (add_le_add (label_rate hc hD 0 u x) (label_rate hc hD 1 u x)).trans_eq
    ring

end
end KWZ.Short
