import KWZ.FamilyGrid
import KWZ.Trim

/-! # Degree trimming with an order threshold depending on the row length -/
namespace KWZ.Family
open SimpleGraph Finset Transition Codegree Trim
open scoped Classical
noncomputable section
variable {j : ℕ} {X Y : Type} [Fintype X] {G F : SimpleGraph X} {B y : ℝ}

omit [Fintype X] in
lemma free_map {K : SimpleGraph Y} (hk : (H j).Free K) (f : X → Y) (hi : Function.Injective f)
    (hm : ∀ x y, G.Adj x y → K.Adj (f x) (f y)) : (H j).Free G := by
  rintro ⟨φ⟩
  apply hk
  refine ⟨⟨⟨fun x => f (φ x),?_⟩,hi.comp φ.injective⟩⟩
  intro x y h
  exact hm _ _ (φ.toHom.map_adj h)

omit [Fintype X] in
lemma free_down (h : (H j).Free G) (hle : F ≤ G) : (H j).Free F :=
  free_map h id Function.injective_id (fun _ _ h => hle h)

omit [Fintype X] in
lemma free_cut (h : (H j).Free G) (s : Finset X) : (H j).Free (restrictTo G s) :=
  free_map h Subtype.val Subtype.val_injective (fun _ _ h => h)

def Bounded (j : ℕ) (B : ℝ) (n : ℕ) : Prop :=
  ∀ {X : Type} [Fintype X], Fintype.card X = n → ∀ G : SimpleGraph X,
    (H j).Free G → arcs G ≤ B * size32 n

lemma sat_size {F : SimpleGraph X} (hy : barrier j ≤ y) (hf : ScaleData j F (y^2)) :
    (#(sat F ((y^2)^1001)):ℝ) ≤ 6*y^3998 := by
  have hy' := (barrier_big j).trans hy
  have hp : 0 < y := by linarith
  have hh := (sat_bound F ((y^2)^1001)).trans hf.capped
  have h₁ : 2 ≤ (y^2)^1001 := by
    exact le_trans (by linarith only [hf.large]) (hf.floor (by decide))
  have h₂ := mul_le_mul_of_nonneg_left h₁ (Nat.cast_nonneg (α := ℝ) #(sat F ((y^2)^1001)))
  apply le_of_mul_le_mul_right _ (pow_pos hp 2002)
  linarith only [hh,h₂]

theorem reduce (hj : Odd j) (hlong : 57 ≤ j) (hg : (H j).Free G) (hy : barrier j ≤ y) (hn : (Fintype.card X:ℝ) = y^4000)
    (hb : 0 ≤ B) (ih : ∀ m < Fintype.card X, Bounded j B m) :
    ∃ F : SimpleGraph X, F ≤ G ∧ ScaleData j F (y^2) ∧ arcs G ≤ arcs F + 32*B*y^5999 := by
  have hy' := (barrier_big j).trans hy
  have hp : 0 < y := by linarith
  let D := (y^2)^1001
  obtain ⟨F,hle,hc,hrem⟩ := maximal_cap G (show 0 ≤ D by unfold D; positivity)
  have hf : ScaleData j F (y^2) :=
    ⟨hj,hlong,free_down hg hle,by rw [hn];ring,by nlinarith only [hy,hy'],hc⟩
  refine ⟨F,hle,hf,?_⟩
  let S := sat F D
  have hs : (#S:ℝ) ≤ 6*y^3998 := sat_size hy hf
  have hs' : 2*#S < Fintype.card X := by
    have ht : 12 < y^2 := by nlinarith only [hy']
    have ht' := mul_lt_mul_of_pos_right ht (pow_pos hp 3998)
    have h'' : 2*(#S:ℝ) < Fintype.card X := by rw [hn];linarith only [ht',hs]
    exact_mod_cast h''
  have hl (u : Finset X) (hu : #u ≤ 2*#S) : arcs (restrictTo G u) ≤ (8*B*y^1999)*#S := by
    have hm : (#u:ℝ) ≤ 2*(#S:ℝ) := by exact_mod_cast hu
    have ht := ih #u (lt_of_le_of_lt hu hs') (Fintype.card_coe u) (restrictTo G u)
      (free_cut hg u)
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

def factor (j : ℕ) : ℝ := 6+(barrier j)^2000
lemma factor_big (j : ℕ) : 6 ≤ factor j := le_add_of_nonneg_right (by unfold barrier;positivity)
lemma factor_pos (j : ℕ) : 0 < factor j := lt_of_lt_of_le (by norm_num) (factor_big j)

lemma bound_step (hj : Odd j) (hlong : 57 ≤ j) (n : ℕ) (ih : ∀ m < n, Bounded j (factor j) m) : Bounded j (factor j) n := by
  intro X _ hx G hg
  subst n
  let y := root (Fintype.card X)
  have hp : 0 ≤ y := root_nonneg _
  have hn : (Fintype.card X:ℝ) = y^4000 := root_order _
  by_cases hy : barrier j ≤ y
  · obtain ⟨F,_,hf,ht⟩ := reduce hj hlong hg hy hn (factor_pos j).le ih
    have hy' := (barrier_big j).trans hy
    rw [norm_eq hp hn]
    have ha : 3 * (y^2)^3000 ≤ ((factor j)/2)*y^6000 := by
      rw [← pow_mul]
      exact mul_le_mul_of_nonneg_right (by linarith only [factor_big j]) (pow_nonneg hp _)
    have hb : 32*(factor j)*y^5999 ≤ ((factor j)/2)*y^6000 := by
      have ht' := mul_le_mul_of_nonneg_right hy' (mul_nonneg (factor_pos j).le (pow_nonneg hp 5999))
      linarith only [ht',mul_nonneg (factor_pos j).le (pow_nonneg hp 5999)]
    have hh := hf.capped.trans ha
    linarith only [ht,hh,hb]
  · apply (crude_norm G hp hn).trans
    apply mul_le_mul_of_nonneg_right _ (size32_nonneg _)
    exact (pow_le_pow_left₀ hp (le_of_not_ge hy) 2000).trans
      (le_add_of_nonneg_left (by norm_num))

theorem uniform_bound (hj : Odd j) (hlong : 57 ≤ j) (n : ℕ) : Bounded j (factor j) n :=
  Nat.strong_induction_on (p := Bounded j (factor j)) n (bound_step hj hlong)

theorem trim (hj : Odd j) (hlong : 57 ≤ j) (hg : (H j).Free G) (hy : barrier j ≤ y) (hn : (Fintype.card X:ℝ) = y^4000) :
    ∃ F : SimpleGraph X, F ≤ G ∧ ScaleData j F (y^2) ∧ arcs G ≤ arcs F + 32*(factor j)*y^5999 :=
  reduce hj hlong hg hy hn (factor_pos j).le (fun m _ => uniform_bound hj hlong m)


end
end KWZ.Family
