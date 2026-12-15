import KWZ.Cuts

/-! # Removing the maximum-degree restriction by induction on order -/
namespace KWZ.Trim
open SimpleGraph Finset Fixed Transition Codegree
open scoped Classical
noncomputable section
variable {X : Type} [Fintype X] {G : SimpleGraph X} {B y : ℝ}

def BoundedAt (B : ℝ) (n : ℕ) : Prop :=
  ∀ {X : Type} [Fintype X], Fintype.card X = n → ∀ G : SimpleGraph X,
    H.Free G → arcs G ≤ B * size32 n

lemma norm_bound {m : ℕ} {y : ℝ} (hy : 0 ≤ y) (hm : (m:ℝ) ≤ 12*y^3998) :
    size32 m ≤ (m:ℝ)*(4*y^1999) := by
  apply (sq_le_sq₀ (size32_nonneg _) (by positivity)).mp
  rw [size32_sq]
  have h' := mul_le_mul_of_nonneg_left hm (sq_nonneg (m:ℝ))
  linarith only [h',mul_nonneg (sq_nonneg (m:ℝ)) (pow_nonneg hy 3998)]

lemma norm_eq {n : ℕ} (hy : 0 ≤ y) (hn : (n:ℝ) = y^4000) : size32 n = y^6000 := by
  apply (sq_eq_sq₀ (size32_nonneg _) (pow_nonneg hy _)).mp
  rw [size32_sq,hn]
  ring

lemma sat_size {F : SimpleGraph X} (hy : 100000 ≤ y) (hf : Grid F (y^2)) :
    (#(sat F ((y^2)^1001)):ℝ) ≤ 6*y^3998 := by
  have hp : 0 < y := by linarith
  have hh := (sat_bound F ((y^2)^1001)).trans hf.capped
  have h₁ : 2 ≤ (y^2)^1001 := by
    exact le_trans (by linarith only [hf.large]) (hf.floor (by decide))
  have h₂ := mul_le_mul_of_nonneg_left h₁ (Nat.cast_nonneg (α := ℝ) #(sat F ((y^2)^1001)))
  apply le_of_mul_le_mul_right _ (pow_pos hp 2002)
  linarith only [hh,h₂]

theorem reduce (hg : H.Free G) (hy : 100000 ≤ y) (hn : (Fintype.card X:ℝ) = y^4000)
    (hb : 0 ≤ B) (ih : ∀ m < Fintype.card X, BoundedAt B m) :
    ∃ F : SimpleGraph X, F ≤ G ∧ Grid F (y^2) ∧ arcs G ≤ arcs F + 32*B*y^5999 := by
  have hp : 0 < y := by linarith
  let D := (y^2)^1001
  obtain ⟨F,hle,hc,hrem⟩ := maximal_cap G (show 0 ≤ D by unfold D; positivity)
  have hf : Grid F (y^2) :=
    ⟨free_sub hg hle,by rw [hn];ring,by nlinarith only [hy],hc⟩
  refine ⟨F,hle,hf,?_⟩
  let S := sat F D
  have hs : (#S:ℝ) ≤ 6*y^3998 := sat_size hy hf
  have hs' : 2*#S < Fintype.card X := by
    have ht : 12 < y^2 := by nlinarith only [hy]
    have ht' := mul_lt_mul_of_pos_right ht (pow_pos hp 3998)
    have h'' : 2*(#S:ℝ) < Fintype.card X := by rw [hn];linarith only [ht',hs]
    exact_mod_cast h''
  have hl (u : Finset X) (hu : #u ≤ 2*#S) : arcs (restrictTo G u) ≤ (8*B*y^1999)*#S := by
    have hm : (#u:ℝ) ≤ 2*(#S:ℝ) := by exact_mod_cast hu
    have ht := ih #u (lt_of_le_of_lt hu hs') (Fintype.card_coe u) (restrictTo G u)
      (free_restrict hg u)
    apply ht.trans
    have hl := norm_bound hp.le (show (#u:ℝ) ≤ 12*y^3998 by linarith only [hm,hs])
    have hh := mul_le_mul_of_nonneg_right hm (pow_pos hp 1999).le
    have hu' : size32 #u ≤ 8*y^1999*#S := by linarith only [hl,hh]
    exact (mul_le_mul_of_nonneg_left hu' hb).trans_eq (by ring)
  have hm : (#S:ℝ) ≤ Fintype.card X := Nat.cast_le.mpr (card_le_univ _)
  have hcut := cut_blocks G S (a := 8*B*y^1999) (by positivity) hl univ
  rw [card_univ] at hcut
  have hcu : cut G S univ ≤ 16*B*y^5999 := by
    apply hcut.trans
    rw [hn]
    rw [hn] at hm
    have ht := mul_le_mul_of_nonneg_left hm (show 0 ≤ 8*B*y^1999 by positivity)
    linarith only [ht]
  apply (remove_bound S hrem).trans
  linarith only [hcu]

def root (n : ℕ) := (n:ℝ)^((↑(4000:ℕ):ℝ)⁻¹)

lemma root_nonneg (n : ℕ) : 0 ≤ root n := Real.rpow_nonneg (Nat.cast_nonneg _) _
lemma root_order (n : ℕ) : (n:ℝ) = (root n)^4000 :=
  (Real.rpow_inv_natCast_pow (Nat.cast_nonneg _) (by decide : (4000:ℕ) ≠ 0)).symm

lemma crude_norm (G : SimpleGraph X) {y : ℝ} (hp : 0 ≤ y)
    (hn : (Fintype.card X:ℝ) = y^4000) :
    arcs G ≤ y^2000 * size32 (Fintype.card X) := by
  apply (arcs_crude G).trans
  rw [norm_eq hp hn,hn]
  exact le_of_eq (by ring)

def constant : ℝ := 6+(100000:ℝ)^2000
lemma constant_big : 6 ≤ constant := le_add_of_nonneg_right (by positivity)
lemma constant_pos : 0 < constant := lt_of_lt_of_le (by norm_num) constant_big

lemma bound_step (n : ℕ) (ih : ∀ m < n, BoundedAt constant m) : BoundedAt constant n := by
  intro X _ hx G hg
  subst n
  let y := root (Fintype.card X)
  have hp : 0 ≤ y := root_nonneg _
  have hn : (Fintype.card X:ℝ) = y^4000 := root_order _
  by_cases hy : 100000 ≤ y
  · obtain ⟨F,_,hf,ht⟩ := reduce hg hy hn constant_pos.le ih
    rw [norm_eq hp hn]
    have ha : 3 * (y^2)^3000 ≤ (constant/2)*y^6000 := by
      rw [← pow_mul]
      exact mul_le_mul_of_nonneg_right (by linarith only [constant_big]) (pow_nonneg hp _)
    have hb : 32*constant*y^5999 ≤ (constant/2)*y^6000 := by
      have ht' := mul_le_mul_of_nonneg_right hy (mul_nonneg constant_pos.le (pow_nonneg hp 5999))
      linarith only [ht',mul_nonneg constant_pos.le (pow_nonneg hp 5999)]
    have hh := hf.capped.trans ha
    linarith only [ht,hh,hb]
  · apply (crude_norm G hp hn).trans
    apply mul_le_mul_of_nonneg_right _ (size32_nonneg _)
    exact (pow_le_pow_left₀ hp (le_of_not_ge hy) 2000).trans
      (le_add_of_nonneg_left (by norm_num))

theorem uniform_bound (n : ℕ) : BoundedAt constant n :=
  Nat.strong_induction_on (p := BoundedAt constant) n bound_step

theorem trim (hg : H.Free G) (hy : 100000 ≤ y) (hn : (Fintype.card X:ℝ) = y^4000) :
    ∃ F : SimpleGraph X, F ≤ G ∧ Grid F (y^2) ∧ arcs G ≤ arcs F + 32*constant*y^5999 :=
  reduce hg hy hn constant_pos.le (fun m _ => uniform_bound m)

end
end KWZ.Trim
