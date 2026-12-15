import KWZ.Quad

/-! # Elementary counts on four coordinates -/
namespace KWZ.Codegree
open SimpleGraph Finset Transition
open scoped Classical
noncomputable section
variable {X : Type*} [Fintype X] {G : SimpleGraph X} {q : X × X} {A : ℝ}

def count4 (p : X → X → X → X → Prop) :=
  ∑ b, ∑ x, ∑ u, ∑ z, pay (p b x u z) 1

lemma count4_mono {p q : X → X → X → X → Prop} (h : ∀ b x u z, p b x u z → q b x u z) :
    count4 p ≤ count4 q :=
  sum_le_sum fun b _ => sum_le_sum fun x _ => sum_le_sum fun u _ => sum_le_sum fun z _ =>
    pay_mono (h b x u z) zero_le_one

lemma count4_join (p q : X → X → X → X → Prop) :
    count4 (fun b x u z => p b x u z ∨ q b x u z) ≤ count4 p + count4 q := by
  simp only [count4,← sum_add_distrib]
  exact sum_le_sum fun _ _ => sum_le_sum fun _ _ => sum_le_sum fun _ _ => sum_le_sum fun _ _ =>
    pay_union _ _ zero_le_one

lemma count4_first (p : X → X → X → X → Prop) :
    count4 (fun a b c d => p b a c d) = count4 p := by
  unfold count4
  rw [sum_comm]

lemma count4_mid (p : X → X → X → X → Prop) :
    count4 (fun a b c d => p a c b d) = count4 p := by
  apply sum_congr rfl
  intro a _
  rw [sum_comm]

lemma count4_end (p : X → X → X → X → Prop) :
    count4 (fun a b c d => p a b d c) = count4 p := by
  apply sum_congr rfl
  intro a _
  apply sum_congr rfl
  intro b _
  rw [sum_comm]

lemma chunks (B : X × X → Prop) (c : X → Prop) :
    count4 (fun b x u z => B (b,x) ∧ c u ∧ c z) = num B * (num c)^2 := by
  have h := num_prod B (fun p : X × X => c p.1 ∧ c p.2)
  rw [num_prod c c] at h
  simpa only [num,Fintype.sum_prod_type,count4,sq] using h

lemma one_cut (c : X → Prop) (b x u : X) (hc : 4 ≤ num c) :
    num c / 4 ≤ num (fun z => c z ∧ b ≠ z ∧ x ≠ z ∧ u ≠ z) := by
  let q := fun z => c z ∧ b ≠ z ∧ x ≠ z ∧ u ≠ z
  have he (a : X) : num (fun z => a = z) = 1 := pay_choose a (fun _ => 1)
  have hh : num c ≤ num (fun z => q z ∨ (b=z ∨ x=z ∨ u=z)) :=
    num_mono (by unfold q; tauto)
  have h₁ := num_or q (fun z => b=z ∨ x=z ∨ u=z)
  have h₂ := num_or (fun z => b=z) (fun z => x=z ∨ u=z)
  have h₃ := num_or (fun z => x=z) (fun z => u=z)
  change _ ≤ num q
  linarith only [hh,h₁,h₂,h₃,he b,he x,he u,hc]

lemma branch (p : X → Prop) {r : ℝ} (q : X → ℝ) (hn : ∀ i, 0 ≤ q i)
    (hc : ∀ i, p i → r ≤ q i) : num p * r ≤ ∑ i, q i := by
  rw [← num_sum]
  exact sum_le_sum fun i _ => pay_test (hn i) (hc i)

lemma count_plain (hr : 4 ≤ r G q) : (r G q)^4 ≤ 64 * count4 (plain G q) := by
  let c := fun z => Stability.common G z q
  let s := num c / 4
  have hc : 4 ≤ num c := hr
  have hs : 0 ≤ s := div_nonneg (num_nn c) (by norm_num)
  have hb (b : X) (h₁ : c b) :
      s^3 ≤ ∑ x, ∑ u, ∑ z, pay (plain G q b x u z) 1 := by
    have hx (x : X) (h₂ : c x ∧ b ≠ x ∧ b ≠ x ∧ b ≠ x) :
        s^2 ≤ ∑ u, ∑ z, pay (plain G q b x u z) 1 := by
      have hu (u : X) (h₃ : c u ∧ b ≠ u ∧ x ≠ u ∧ x ≠ u) :
          s ≤ ∑ z, pay (plain G q b x u z) 1 := by
        apply (one_cut c b x u hc).trans
        change _ ≤ num (fun z => plain G q b x u z)
        apply num_mono
        rintro z ⟨hz,hbz,hxz,huz⟩
        exact ⟨h₁,h₂.1,h₃.1,hz,h₂.2.1,h₃.2.1,hbz,h₃.2.2.1,hxz,huz⟩
      rw [sq]
      apply (mul_le_mul_of_nonneg_right (one_cut c b x x hc) hs).trans
      exact branch _ _ (fun _ => sum_nonneg fun _ _ => pay_nonneg _ zero_le_one) hu
    rw [show s^3 = s * s^2 by ring]
    apply (mul_le_mul_of_nonneg_right (one_cut c b b b hc) (sq_nonneg s)).trans
    exact branch _ _ (fun _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ =>
      pay_nonneg _ zero_le_one) hx
  have h : num c * s^3 ≤ count4 (plain G q) :=
    branch c _ (fun _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ =>
      pay_nonneg _ zero_le_one) hb
  change (num c)^4 ≤ _
  unfold s at h
  linarith only [h]

def highPair (G : SimpleGraph X) (A : ℝ) (q : X × X) (p : X × X) :=
  joined G p q ∧ A < r G p

lemma six_cover (hq : Live q) (A : ℝ) : count4 (plain G q) ≤
    count4 (flat G A q) + 6 * (num (highPair G A q) * r G q ^ 2) := by
  let c := fun x => Stability.common G x q
  let B := highPair G A q
  let F₀ := flat G A q
  let F₁ := fun b x u z => B (b,x) ∧ c u ∧ c z
  let F₂ := fun b x u z => B (b,u) ∧ c x ∧ c z
  let F₃ := fun b x u z => B (b,z) ∧ c x ∧ c u
  let F₄ := fun b x u z => B (x,u) ∧ c b ∧ c z
  let F₅ := fun b x u z => B (x,z) ∧ c b ∧ c u
  let F₆ := fun b x u z => B (u,z) ∧ c b ∧ c x
  let J := fun (p s : X → X → X → X → Prop) b x u z => p b x u z ∨ s b x u z
  have h : count4 (plain G q) ≤ count4 (J F₀ (J F₁ (J F₂ (J F₃ (J F₄ (J F₅ F₆)))))) := by
    apply count4_mono
    intro b x u z hh
    obtain ⟨hb,hx,hu,hz,hbx,hbu,hbz,hxu,hxz,huz⟩ := hh
    by_cases h₁ : A < r G (b,x)
    · exact .inr (.inl ⟨⟨⟨hbx,hq,hb,hx⟩,h₁⟩,hu,hz⟩)
    by_cases h₂ : A < r G (b,u)
    · exact .inr (.inr (.inl ⟨⟨⟨hbu,hq,hb,hu⟩,h₂⟩,hx,hz⟩))
    by_cases h₃ : A < r G (b,z)
    · exact .inr (.inr (.inr (.inl ⟨⟨⟨hbz,hq,hb,hz⟩,h₃⟩,hx,hu⟩)))
    by_cases h₄ : A < r G (x,u)
    · exact .inr (.inr (.inr (.inr (.inl ⟨⟨⟨hxu,hq,hx,hu⟩,h₄⟩,hb,hz⟩))))
    by_cases h₅ : A < r G (x,z)
    · exact .inr (.inr (.inr (.inr (.inr (.inl ⟨⟨⟨hxz,hq,hx,hz⟩,h₅⟩,hb,hu⟩)))))
    by_cases h₆ : A < r G (u,z)
    · exact .inr (.inr (.inr (.inr (.inr (.inr ⟨⟨⟨huz,hq,hu,hz⟩,h₆⟩,hb,hx⟩)))))
    exact .inl ⟨hb,hx,hu,hz,⟨hbx,le_of_not_gt h₁⟩,⟨hbu,le_of_not_gt h₂⟩,
      ⟨hbz,le_of_not_gt h₃⟩,⟨hxu,le_of_not_gt h₄⟩,⟨hxz,le_of_not_gt h₅⟩,⟨huz,le_of_not_gt h₆⟩⟩
  have hu (p s : X → X → X → X → Prop) : count4 (J p s) ≤ count4 p + count4 s :=
    count4_join p s
  have h₁ : count4 F₁ = num B * r G q ^ 2 := chunks B c
  have h₂ : count4 F₂ = count4 F₁ := count4_mid F₁
  have h₃ : count4 F₃ = count4 F₂ := count4_end F₂
  have h₄ : count4 F₄ = count4 F₂ := count4_first F₂
  have h₅ : count4 F₅ = count4 F₃ := count4_first F₃
  have h₆ : count4 F₆ = count4 F₅ := count4_mid F₅
  change _ ≤ count4 F₀ + 6 * (num B * r G q ^ 2)
  linarith only [h,h₁,h₂,h₃,h₄,h₅,h₆,hu F₀ (J F₁ (J F₂ (J F₃ (J F₄ (J F₅ F₆))))),
    hu F₁ (J F₂ (J F₃ (J F₄ (J F₅ F₆)))),hu F₂ (J F₃ (J F₄ (J F₅ F₆))),
    hu F₃ (J F₄ (J F₅ F₆)),hu F₄ (J F₅ F₆),hu F₅ F₆]

end
end KWZ.Codegree
